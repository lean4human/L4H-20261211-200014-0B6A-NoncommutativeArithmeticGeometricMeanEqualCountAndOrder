import Target

def rrVec0 : Fin 5 → ℝ := ![1, 0, 0, 0, 0]

def rrMat (k : Fin 5) : Matrix (Fin 5) (Fin 5) ℝ :=
  match k with
  | 0 => !![25, 20, 0, 0, 0;
            20, 16, 0, 0, 0;
             0,  0, 16, 0, 0;
             0,  0,  0, 0, 0;
             0,  0,  0, 0, 0]
  | 1 => !![25, -20, 0, 0, 0;
           -20,  16, 0, 0, 0;
             0,   0, 16, 0, 0;
             0,   0,  0, 0, 0;
             0,   0,  0, 0, 0]
  | 2 => !![25, 0, 20, 0, 0;
             0, 16, 0, 0, 0;
            20, 0, 16, 0, 0;
             0, 0,  0, 0, 0;
             0, 0,  0, 0, 0]
  | 3 => !![25, 0, -20, 0, 0;
             0, 16,  0, 0, 0;
           -20, 0,  16, 0, 0;
             0, 0,   0, 0, 0;
             0, 0,   0, 0, 0]
  | 4 => !![0,  0,  0, 0, 0;
            0, 36,  0, 0, 0;
            0,  0, 36, 0, 0;
            0,  0,  0, 0, 0;
            0,  0,  0, 0, 0]

lemma rrMat_psd (k : Fin 5) : (rrMat k).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · fin_cases k <;> ext i j <;> fin_cases i <;> fin_cases j <;> norm_num [rrMat]
  · intro x
    fin_cases k
    · simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_five, rrMat,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      nlinarith [sq_nonneg (5 * x 0 + 4 * x 1), sq_nonneg (4 * x 2)]
    · simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_five, rrMat,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      nlinarith [sq_nonneg (5 * x 0 - 4 * x 1), sq_nonneg (4 * x 2)]
    · simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_five, rrMat,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      nlinarith [sq_nonneg (5 * x 0 + 4 * x 2), sq_nonneg (4 * x 1)]
    · simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_five, rrMat,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      nlinarith [sq_nonneg (5 * x 0 - 4 * x 2), sq_nonneg (4 * x 1)]
    · simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_five, rrMat,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      nlinarith [sq_nonneg (6 * x 1), sq_nonneg (6 * x 2)]

lemma rrArith_eq :
    ((5 : ℝ)⁻¹ • Finset.univ.sum rrMat) = Matrix.diagonal ![20, 20, 20, 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Fin.sum_univ_five, rrMat, Matrix.diagonal] <;> norm_num

lemma rrArith_pow5 :
    (((5 : ℝ)⁻¹ • Finset.univ.sum rrMat) ^ 5) =
      Matrix.diagonal ![3200000, 3200000, 3200000, 0, 0] := by
  rw [rrArith_eq, Matrix.diagonal_pow]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal] <;> norm_num

def rrStepZ (k : Fin 5) (v : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  match k with
  | 0 => (25 * v.1 + 20 * v.2.1, 20 * v.1 + 16 * v.2.1, 16 * v.2.2)
  | 1 => (25 * v.1 - 20 * v.2.1, -20 * v.1 + 16 * v.2.1, 16 * v.2.2)
  | 2 => (25 * v.1 + 20 * v.2.2, 16 * v.2.1, 20 * v.1 + 16 * v.2.2)
  | 3 => (25 * v.1 - 20 * v.2.2, 16 * v.2.1, -20 * v.1 + 16 * v.2.2)
  | 4 => (0, 36 * v.2.1, 36 * v.2.2)

def rrEmbed (v : ℤ × ℤ × ℤ) : Fin 5 → ℝ :=
  ![(v.1 : ℝ), (v.2.1 : ℝ), (v.2.2 : ℝ), 0, 0]

lemma rrMat_mulVec_embed (k : Fin 5) (v : ℤ × ℤ × ℤ) :
    Matrix.mulVec (rrMat k) (rrEmbed v) = rrEmbed (rrStepZ k v) := by
  fin_cases k <;> ext i <;> fin_cases i <;>
    simp [rrMat, rrEmbed, rrStepZ, Matrix.mulVec, dotProduct, Fin.sum_univ_five] <;> ring

def rrAdd3 (a b : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  (a.1 + b.1, a.2.1 + b.2.1, a.2.2 + b.2.2)

lemma rrEmbed_add (a b : ℤ × ℤ × ℤ) :
    rrEmbed (rrAdd3 a b) = rrEmbed a + rrEmbed b := by
  ext i
  fin_cases i <;> simp [rrEmbed, rrAdd3]

lemma rrEmbed_zero : rrEmbed (0, 0, 0) = 0 := by
  ext i
  fin_cases i <;> simp [rrEmbed]

def rrFoldZ : List (Fin 5) → ℤ × ℤ × ℤ
  | [] => (1, 0, 0)
  | k :: ks => rrStepZ k (rrFoldZ ks)

lemma rrProd_mulVec_e0 (l : List (Fin 5)) :
    Matrix.mulVec (l.map rrMat).prod rrVec0 = rrEmbed (rrFoldZ l) := by
  induction l with
  | nil =>
    ext i
    fin_cases i <;> simp [rrVec0, rrEmbed, rrFoldZ]
  | cons k ks ih =>
    rw [List.map_cons, List.prod_cons, ← Matrix.mulVec_mulVec, ih, rrFoldZ, rrMat_mulVec_embed]

def rrInsertEverywhere (x : Fin 5) : List (Fin 5) → List (List (Fin 5))
  | [] => [[x]]
  | y :: ys => (x :: y :: ys) :: (rrInsertEverywhere x ys).map (fun l => y :: l)

def rrPerms : List (Fin 5) → List (List (Fin 5))
  | [] => [[]]
  | x :: xs => (rrPerms xs).flatMap (rrInsertEverywhere x)

def rrRem (k : Fin 5) : List (Fin 5) :=
  ([0, 1, 2, 3, 4] : List (Fin 5)).erase k

def rrBucket (k : Fin 5) : List (List (Fin 5)) :=
  (rrPerms (rrRem k)).map (fun l => k :: l)

def rrPermList : List (List (Fin 5)) :=
  ([0, 1, 2, 3, 4] : List (Fin 5)).flatMap rrBucket

def rrListSum (l : List (List (Fin 5))) : ℤ × ℤ × ℤ :=
  l.foldl (fun acc p => rrAdd3 acc (rrFoldZ p)) (0, 0, 0)

lemma rrInsertEverywhere_mem (x : Fin 5) (l p : List (Fin 5))
    (h : p ∈ rrInsertEverywhere x l) : List.Perm p (x :: l) := by
  induction l generalizing p with
  | nil =>
    simp only [rrInsertEverywhere, List.mem_singleton] at h
    subst h
    exact List.Perm.refl _
  | cons y ys ih =>
    simp only [rrInsertEverywhere, List.mem_cons, List.mem_map] at h
    rcases h with rfl | ⟨q, hq, rfl⟩
    · exact List.Perm.refl _
    · exact (List.Perm.cons y (ih q hq)).trans (List.Perm.swap x y ys)

lemma rrPerms_mem (l p : List (Fin 5)) (h : p ∈ rrPerms l) : List.Perm p l := by
  induction l generalizing p with
  | nil =>
    simp only [rrPerms, List.mem_singleton] at h
    subst h
    exact List.Perm.refl _
  | cons x xs ih =>
    simp only [rrPerms, List.mem_flatMap] at h
    rcases h with ⟨q, hq, hp⟩
    exact (rrInsertEverywhere_mem x q p hp).trans (List.Perm.cons x (ih q hq))

lemma rrBucket_mem (k : Fin 5) (p : List (Fin 5)) (h : p ∈ rrBucket k) :
    List.Perm p [0, 1, 2, 3, 4] := by
  simp only [rrBucket, List.mem_map] at h
  rcases h with ⟨q, hq, rfl⟩
  have h1 : List.Perm q (rrRem k) := rrPerms_mem _ q hq
  have h2 : List.Perm (k :: rrRem k) [0, 1, 2, 3, 4] := by
    have hmem : k ∈ ([0, 1, 2, 3, 4] : List (Fin 5)) := by fin_cases k <;> simp
    exact (List.perm_cons_erase hmem).symm
  exact (List.Perm.cons k h1).trans h2

lemma rrPermList_mem (p : List (Fin 5)) (h : p ∈ rrPermList) :
    List.Perm p [0, 1, 2, 3, 4] := by
  simp only [rrPermList, List.mem_flatMap] at h
  rcases h with ⟨k, _, hp⟩
  exact rrBucket_mem k p hp

lemma rrBucket_nodup (k : Fin 5) : (rrBucket k).Nodup := by
  fin_cases k <;> decide

lemma rrBucket_length (k : Fin 5) : (rrBucket k).length = 24 := by
  fin_cases k <;> decide

lemma rrPermList_length : rrPermList.length = 120 := by
  simp [rrPermList, rrBucket_length]

lemma rrPermList_nodup : rrPermList.Nodup := by
  rw [rrPermList, List.nodup_flatMap]
  refine ⟨fun k _ => rrBucket_nodup k, ?_⟩
  have hnd : ([0, 1, 2, 3, 4] : List (Fin 5)).Nodup := by decide
  refine hnd.imp_of_mem ?_
  intro a b _ _ hab p hpa hpb
  simp only [rrBucket, List.mem_map] at hpa hpb
  rcases hpa with ⟨qa, _, rfl⟩
  rcases hpb with ⟨qb, _, hEq⟩
  exact hab (List.cons.inj hEq).1.symm

lemma rrFoldl_embed (l : List (List (Fin 5))) (acc : ℤ × ℤ × ℤ) :
    rrEmbed (l.foldl (fun a p => rrAdd3 a (rrFoldZ p)) acc) =
      rrEmbed acc + (l.map (fun p => rrEmbed (rrFoldZ p))).sum := by
  induction l generalizing acc with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, rrEmbed_add, add_assoc]

lemma rrListSum_embed (l : List (List (Fin 5))) :
    (l.map (fun p => rrEmbed (rrFoldZ p))).sum = rrEmbed (rrListSum l) := by
  have h := rrFoldl_embed l (0, 0, 0)
  rw [rrEmbed_zero, zero_add] at h
  exact h.symm

lemma rrBucketSum_0 : rrListSum (rrBucket 0) = (-99158400, -79326720, 0) := by decide
lemma rrBucketSum_1 : rrListSum (rrBucket 1) = (-99158400, 79326720, 0) := by decide
lemma rrBucketSum_2 : rrListSum (rrBucket 2) = (-99158400, 0, -79326720) := by decide
lemma rrBucketSum_3 : rrListSum (rrBucket 3) = (-99158400, 0, 79326720) := by decide
lemma rrBucketSum_4 : rrListSum (rrBucket 4) = (0, 0, 0) := by decide

def rrToList (σ : Equiv.Perm (Fin 5)) : List (Fin 5) :=
  (List.ofFn (fun i : Fin 5 => σ i)).reverse

lemma rrToList_inj : Function.Injective rrToList := by
  intro σ τ h
  have h1 : List.ofFn (fun i : Fin 5 => σ i) = List.ofFn (fun i : Fin 5 => τ i) :=
    List.reverse_injective h
  have h2 : (fun i : Fin 5 => σ i) = (fun i : Fin 5 => τ i) :=
    List.ofFn_injective h1
  exact Equiv.ext (fun i => congrFun h2 i)

lemma rrPerm_mem_image (p : List (Fin 5)) (hp : List.Perm p [0, 1, 2, 3, 4]) :
    ∃ σ : Equiv.Perm (Fin 5), rrToList σ = p := by
  have hlen : p.length = 5 := by
    have := hp.length_eq
    simpa using this
  have hnd : p.Nodup := by
    have hnd0 : ([0, 1, 2, 3, 4] : List (Fin 5)).Nodup := by decide
    exact hp.nodup_iff.2 hnd0
  let f : Fin 5 → Fin 5 := fun i => p.reverse[i.val]'(by simp [hlen])
  have hf_inj : Function.Injective f := by
    intro i j hij
    have hnd_rev : p.reverse.Nodup := List.nodup_reverse.2 hnd
    have hval := (List.Nodup.getElem_inj_iff hnd_rev).1 hij
    exact Fin.ext hval
  let σ : Equiv.Perm (Fin 5) := Equiv.ofBijective f (Finite.injective_iff_bijective.1 hf_inj)
  refine ⟨σ, ?_⟩
  rw [rrToList]
  have hof : List.ofFn (fun i : Fin 5 => σ i) = p.reverse := by
    apply List.ext_getElem
    · simp [hlen]
    · intro i hi1 hi2
      rw [List.getElem_ofFn]
      rfl
  rw [hof, List.reverse_reverse]

lemma rrImage_eq : Finset.univ.image rrToList = rrPermList.toFinset := by
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro p hp
    have hperm : List.Perm p [0, 1, 2, 3, 4] := rrPermList_mem p (List.mem_toFinset.1 hp)
    rcases rrPerm_mem_image p hperm with ⟨σ, rfl⟩
    exact Finset.mem_image_of_mem rrToList (Finset.mem_univ σ)
  · rw [Finset.card_image_of_injective _ rrToList_inj, List.toFinset_card_of_nodup rrPermList_nodup,
      rrPermList_length, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    norm_num

lemma rrSum_mulVec_e0 :
    Matrix.mulVec (Finset.univ.sum (fun σ : Equiv.Perm (Fin 5) =>
      (List.ofFn (fun i : Fin 5 => rrMat (σ i))).reverse.prod)) rrVec0 =
    rrEmbed (-396633600, 0, 0) := by
  rw [Matrix.sum_mulVec]
  have h1 : ∀ σ : Equiv.Perm (Fin 5),
      Matrix.mulVec (List.ofFn (fun i : Fin 5 => rrMat (σ i))).reverse.prod rrVec0 =
      rrEmbed (rrFoldZ (rrToList σ)) := by
    intro σ
    rw [← rrProd_mulVec_e0 (rrToList σ), rrToList, List.map_reverse, List.map_ofFn]
    rfl
  simp_rw [h1]
  rw [← Finset.sum_image (f := fun p => rrEmbed (rrFoldZ p)) (g := rrToList)
    (fun a _ b _ h => rrToList_inj h), rrImage_eq]
  rw [List.sum_toFinset _ rrPermList_nodup, rrPermList]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_append, List.sum_append]
  rw [rrListSum_embed, rrListSum_embed, rrListSum_embed, rrListSum_embed, rrListSum_embed]
  rw [rrBucketSum_0, rrBucketSum_1, rrBucketSum_2, rrBucketSum_3, rrBucketSum_4]
  ext i
  fin_cases i <;> norm_num [rrEmbed]

lemma rrBddAbove (B : Matrix (Fin 5) (Fin 5) ℝ) :
    BddAbove {r : ℝ | ∃ x : Fin 5 → ℝ,
      Real.sqrt (Finset.univ.sum (fun i : Fin 5 => (x i) ^ 2)) = 1 ∧
      r = Real.sqrt (Finset.univ.sum (fun i : Fin 5 => (Matrix.mulVec B x i) ^ 2))} := by
  refine ⟨Real.sqrt (Finset.univ.sum (fun i : Fin 5 =>
    (Finset.univ.sum (fun j : Fin 5 => |B i j|)) ^ 2)), ?_⟩
  rintro r ⟨x, hx, rfl⟩
  have hx1 : Finset.univ.sum (fun i : Fin 5 => (x i) ^ 2) = 1 := by
    have hnn : 0 ≤ Finset.univ.sum (fun i : Fin 5 => (x i) ^ 2) :=
      Finset.sum_nonneg (fun i _ => sq_nonneg _)
    have hsq := congrArg (fun t : ℝ => t ^ 2) hx
    simpa [Real.sq_sqrt hnn] using hsq
  have hxi : ∀ j : Fin 5, |x j| ≤ 1 := by
    intro j
    have hle : (x j) ^ 2 ≤ Finset.univ.sum (fun i : Fin 5 => (x i) ^ 2) :=
      Finset.single_le_sum (fun i _ => sq_nonneg (x i)) (Finset.mem_univ j)
    rw [hx1] at hle
    nlinarith [sq_abs (x j), abs_nonneg (x j)]
  apply Real.sqrt_le_sqrt
  apply Finset.sum_le_sum
  intro i _
  have habs : |Matrix.mulVec B x i| ≤ Finset.univ.sum (fun j : Fin 5 => |B i j|) := by
    calc |Matrix.mulVec B x i|
        = |Finset.univ.sum (fun j : Fin 5 => B i j * x j)| := rfl
      _ ≤ Finset.univ.sum (fun j : Fin 5 => |B i j * x j|) := Finset.abs_sum_le_sum_abs _ _
      _ = Finset.univ.sum (fun j : Fin 5 => |B i j| * |x j|) := by
            simp_rw [abs_mul]
      _ ≤ Finset.univ.sum (fun j : Fin 5 => |B i j| * 1) := by
            apply Finset.sum_le_sum
            intro j _
            exact mul_le_mul_of_nonneg_left (hxi j) (abs_nonneg _)
      _ = Finset.univ.sum (fun j : Fin 5 => |B i j|) := by simp
  nlinarith [sq_abs (Matrix.mulVec B x i), abs_nonneg (Matrix.mulVec B x i),
    Finset.sum_nonneg (fun j (_ : j ∈ (Finset.univ : Finset (Fin 5))) => abs_nonneg (B i j))]

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  have h5 := h 5 rrMat (by norm_num) rrMat_psd
  dsimp only at h5
  have he0 : Real.sqrt (Finset.univ.sum (fun i : Fin 5 => (rrVec0 i) ^ 2)) = 1 := by
    simp [rrVec0, Fin.sum_univ_five]
  have hpm_mul :
      Matrix.mulVec (((Nat.factorial 5 : ℝ)⁻¹ • Finset.univ.sum (fun σ : Equiv.Perm (Fin 5) =>
        (List.ofFn (fun i : Fin 5 => rrMat (σ i))).reverse.prod))) rrVec0 =
      ![-3305280, 0, 0, 0, 0] := by
    rw [Matrix.smul_mulVec, rrSum_mulVec_e0]
    ext i
    fin_cases i <;> norm_num [rrEmbed]
  have hpm_ge : (3305280 : ℝ) ≤
      sSup {r : ℝ | ∃ x : Fin 5 → ℝ,
        Real.sqrt (Finset.univ.sum (fun i : Fin 5 => (x i) ^ 2)) = 1 ∧
        r = Real.sqrt (Finset.univ.sum (fun i : Fin 5 =>
          (Matrix.mulVec (((Nat.factorial 5 : ℝ)⁻¹ •
            Finset.univ.sum (fun σ : Equiv.Perm (Fin 5) =>
              (List.ofFn (fun i : Fin 5 => rrMat (σ i))).reverse.prod))) x i) ^ 2))} := by
    refine le_csSup (rrBddAbove _) ?_
    refine ⟨rrVec0, he0, ?_⟩
    rw [hpm_mul]
    simp only [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num
  have ham_le :
      sSup {r : ℝ | ∃ x : Fin 5 → ℝ,
        Real.sqrt (Finset.univ.sum (fun i : Fin 5 => (x i) ^ 2)) = 1 ∧
        r = Real.sqrt (Finset.univ.sum (fun i : Fin 5 =>
          (Matrix.mulVec (((5 : ℝ)⁻¹ • Finset.univ.sum rrMat) ^ 5) x i) ^ 2))} ≤
      (3200000 : ℝ) := by
    apply csSup_le
    · exact ⟨_, ⟨rrVec0, he0, rfl⟩⟩
    · rintro r ⟨x, hx, rfl⟩
      have hx1 : Finset.univ.sum (fun i : Fin 5 => (x i) ^ 2) = 1 := by
        have hnn : 0 ≤ Finset.univ.sum (fun i : Fin 5 => (x i) ^ 2) :=
          Finset.sum_nonneg (fun i _ => sq_nonneg _)
        have hsq := congrArg (fun t : ℝ => t ^ 2) hx
        simpa [Real.sq_sqrt hnn] using hsq
      rw [rrArith_pow5]
      have hle :
          Finset.univ.sum (fun i : Fin 5 =>
            (Matrix.mulVec (Matrix.diagonal ![3200000, 3200000, 3200000, 0, 0]) x i) ^ 2) ≤
          (3200000 : ℝ) ^ 2 := by
        simp only [Fin.sum_univ_five, Matrix.mulVec_diagonal, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val] at hx1 ⊢
        nlinarith [sq_nonneg (x 3), sq_nonneg (x 4)]
      calc Real.sqrt (Finset.univ.sum (fun i : Fin 5 =>
            (Matrix.mulVec (Matrix.diagonal ![3200000, 3200000, 3200000, 0, 0]) x i) ^ 2))
          ≤ Real.sqrt ((3200000 : ℝ) ^ 2) := Real.sqrt_le_sqrt hle
        _ = 3200000 := by norm_num
  linarith
