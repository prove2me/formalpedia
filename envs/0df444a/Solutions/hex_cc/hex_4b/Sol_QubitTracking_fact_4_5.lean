-- Prove2me | solution 1 for QubitTracking.fact_4_5
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T00:13:51.180189+00:00
-- url     : https://prove2.me/submissions/b6895d32-0490-4800-abf1-638b21802305

import Definitions.hex_45.hex_4f.Def_QubitTracking_anchorVec

section
set_option autoImplicit false

open Matrix

namespace QubitTracking.Dev.F45

variable {d : ℕ}

/-- inverse matrix of an element of GL -/
def Ui (U : GL (Fin d) (ZMod 2)) : Matrix (Fin d) (Fin d) (ZMod 2) := ((U⁻¹ : GL (Fin d) (ZMod 2)) : Matrix (Fin d) (Fin d) (ZMod 2))

def Um (U : GL (Fin d) (ZMod 2)) : Matrix (Fin d) (Fin d) (ZMod 2) := (U : Matrix (Fin d) (Fin d) (ZMod 2))

lemma Ui_mul (U : GL (Fin d) (ZMod 2)) : Ui U * Um U = 1 := by
  unfold Ui Um; rw [← Units.val_mul]; simp

lemma Um_mul (U : GL (Fin d) (ZMod 2)) : Um U * Ui U = 1 := by
  unfold Ui Um; rw [← Units.val_mul]; simp

lemma Ui_mulVec_Um (U : GL (Fin d) (ZMod 2)) (y : Bits (Fin d)) : Ui U *ᵥ (Um U *ᵥ y) = y := by
  rw [Matrix.mulVec_mulVec, Ui_mul, Matrix.one_mulVec]

lemma Um_mulVec_Ui (U : GL (Fin d) (ZMod 2)) (y : Bits (Fin d)) : Um U *ᵥ (Ui U *ᵥ y) = y := by
  rw [Matrix.mulVec_mulVec, Um_mul, Matrix.one_mulVec]

lemma col_eq (U : GL (Fin d) (ZMod 2)) (j : Fin d) :
    (fun i => (U : Matrix (Fin d) (Fin d) (ZMod 2)) i j) = Um U *ᵥ Pi.single j 1 := by
  ext i; simp [Um, Matrix.mulVec, dotProduct, Pi.single_apply]

/-- membership in `colSpan` in `U⁻¹`-coordinates. -/
lemma mem_colSpan_iff (U : GL (Fin d) (ZMod 2)) (k : ℕ) (s : Bits (Fin d)) :
    s ∈ colSpan U k ↔ ∀ i : Fin d, k ≤ (i : ℕ) → (Ui U *ᵥ s) i = 0 := by
  constructor
  · intro hs
    let P : Submodule (ZMod 2) (Bits (Fin d)) :=
      { carrier := {s | ∀ i : Fin d, k ≤ (i : ℕ) → (Ui U *ᵥ s) i = 0}
        add_mem' := by
          intro a b ha hb i hi
          simp [Matrix.mulVec_add, ha i hi, hb i hi]
        zero_mem' := by intro i _; simp
        smul_mem' := by
          intro c a ha i hi
          simp [Matrix.mulVec_smul, ha i hi] }
    have : colSpan U k ≤ P := by
      unfold colSpan
      rw [Submodule.span_le]
      rintro x ⟨j, hj, rfl⟩
      intro i hi
      show (Ui U *ᵥ _) i = 0
      rw [col_eq, Ui_mulVec_Um]
      have : i ≠ j := by
        intro h; subst h; omega
      simp [Pi.single_apply, this]
    exact this hs
  · intro h
    have hs : s = ∑ j : Fin d, (Ui U *ᵥ s) j • (fun i => (U : Matrix (Fin d) (Fin d) (ZMod 2)) i j) := by
      ext i
      conv_lhs => rw [← Um_mulVec_Ui U s]
      simp [Um, Matrix.mulVec, dotProduct, mul_comm]
    rw [hs]
    refine Submodule.sum_mem _ (fun j _ => ?_)
    by_cases hj : (j : ℕ) < k
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, hj, rfl⟩)
    · rw [h j (by omega)]; simp

/-- membership in the dual of `colSpan` -/
lemma mem_perp_colSpan_iff (U : GL (Fin d) (ZMod 2)) (k : ℕ) (z : Bits (Fin d)) :
    z ∈ perp (colSpan U k) ↔ ∀ j : Fin d, (j : ℕ) < k → ((Um U)ᵀ *ᵥ z) j = 0 := by
  constructor
  · intro h j hj
    have := h _ (Submodule.subset_span ⟨j, hj, rfl⟩)
    simpa [Matrix.mulVec, dotProduct, Um, mul_comm] using this
  · intro h s hs
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hs
    · rintro x ⟨j, hj, rfl⟩
      have := h j hj
      simpa [Matrix.mulVec, dotProduct, Um, mul_comm] using this
    · simp
    · intro x y _ _ hx hy; simp [dotProduct_add, hx, hy]
    · intro a x _ hx; simp [dotProduct_smul, hx]

end QubitTracking.Dev.F45
end

section
set_option autoImplicit false

open Matrix

namespace QubitTracking.Dev.F45

variable {d : ℕ}

/-- block indices -/
def i1 (a b c : ℕ) (hd : a + b + c = d) (i : Fin a) : Fin d := ⟨i, by omega⟩
def i2 (a b c : ℕ) (hd : a + b + c = d) (i : Fin b) : Fin d := ⟨a + i, by omega⟩
def i3 (a b c : ℕ) (hd : a + b + c = d) (i : Fin c) : Fin d := ⟨a + b + i, by omega⟩

/-- the block equivalence -/
def blockEquiv (a b c : ℕ) (hd : a + b + c = d) : Fin a ⊕ Fin b ⊕ Fin c ≃ Fin d :=
  ((Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans finSumFinEquiv).trans
    (finCongr (by omega))

lemma blockEquiv_inl (a b c : ℕ) (hd : a + b + c = d) (i : Fin a) :
    blockEquiv a b c hd (Sum.inl i) = i1 a b c hd i := by
  apply Fin.ext; simp [blockEquiv, i1, finSumFinEquiv]

lemma blockEquiv_inr_inl (a b c : ℕ) (hd : a + b + c = d) (i : Fin b) :
    blockEquiv a b c hd (Sum.inr (Sum.inl i)) = i2 a b c hd i := by
  apply Fin.ext; simp [blockEquiv, i2, finSumFinEquiv]

lemma blockEquiv_inr_inr (a b c : ℕ) (hd : a + b + c = d) (i : Fin c) :
    blockEquiv a b c hd (Sum.inr (Sum.inr i)) = i3 a b c hd i := by
  apply Fin.ext; simp [blockEquiv, i3, finSumFinEquiv]; omega

lemma sum_blocks {M : Type*} [AddCommMonoid M] (a b c : ℕ) (hd : a + b + c = d) (f : Fin d → M) :
    ∑ i, f i = (∑ j : Fin a, f (i1 a b c hd j)) + (∑ j : Fin b, f (i2 a b c hd j)) +
      ∑ j : Fin c, f (i3 a b c hd j) := by
  rw [← (blockEquiv a b c hd).sum_comp f, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [blockEquiv_inl, blockEquiv_inr_inl, blockEquiv_inr_inr, add_assoc]

/-- every index is in a block -/
lemma blocks_cases (a b c : ℕ) (hd : a + b + c = d) (i : Fin d) :
    (∃ j, i = i1 a b c hd j) ∨ (∃ j, i = i2 a b c hd j) ∨ ∃ j, i = i3 a b c hd j := by
  obtain ⟨x, rfl⟩ := (blockEquiv a b c hd).surjective i
  rcases x with j | j | j
  · exact Or.inl ⟨j, blockEquiv_inl a b c hd j⟩
  · exact Or.inr (Or.inl ⟨j, blockEquiv_inr_inl a b c hd j⟩)
  · exact Or.inr (Or.inr ⟨j, blockEquiv_inr_inr a b c hd j⟩)

section blk
variable (nh ne ns : ℕ) (hd : nh + ne + ns = d)

lemma blk_i1 (a : Bits (Fin nh)) (b : Bits (Fin ne)) (c : Bits (Fin ns)) (j : Fin nh) :
    blk (d := d) a b c (i1 nh ne ns hd j) = a j := by
  simp [blk, i1]

lemma blk_i2 (a : Bits (Fin nh)) (b : Bits (Fin ne)) (c : Bits (Fin ns)) (j : Fin ne) :
    blk (d := d) a b c (i2 nh ne ns hd j) = b j := by
  have h1 : ¬ (nh + (j : ℕ) < nh) := by omega
  have h2 : nh + (j : ℕ) < nh + ne := by omega
  simp [blk, i2, h1, h2]

lemma blk_val3 (a : Bits (Fin nh)) (b : Bits (Fin ne)) (c : Bits (Fin ns)) (j : Fin ns)
    (i : Fin d) (hi : (i : ℕ) = nh + ne + j) : blk (d := d) a b c i = c j := by
  simp only [blk]
  rw [dif_neg (by omega), dif_neg (by omega), dif_pos (by omega)]
  exact congrArg c (Fin.ext (by simp; omega))

lemma blk_i3 (a : Bits (Fin nh)) (b : Bits (Fin ne)) (c : Bits (Fin ns)) (j : Fin ns) :
    blk (d := d) a b c (i3 nh ne ns hd j) = c j :=
  blk_val3 nh ne ns a b c j _ rfl

end blk

end QubitTracking.Dev.F45
end

section
set_option autoImplicit false

open Matrix

namespace QubitTracking.Dev.F45

variable {d : ℕ}

lemma dot_transpose_mulVec (M : Matrix (Fin d) (Fin d) (ZMod 2)) (s y : Bits (Fin d)) :
    s ⬝ᵥ (Mᵀ *ᵥ y) = (M *ᵥ s) ⬝ᵥ y := by
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

lemma sub_blk_mem (nh ne ns : ℕ) (hd : nh + ne + ns = d) (c : Bits (Fin d)) (x : Bits (Fin ne))
    (v' : Bits (Fin ns)) :
    (∀ i : Fin d, nh ≤ (i : ℕ) →
      c i - blk (nh := nh) (ns := ns) 0 x 0 i - blk (nh := nh) (ne := ne) 0 0 v' i = 0) ↔
    (∀ i, c (i2 nh ne ns hd i) = x i) ∧ ∀ k, c (i3 nh ne ns hd k) = v' k := by
  constructor
  · intro h
    refine ⟨fun i => ?_, fun k => ?_⟩
    · have := h (i2 nh ne ns hd i) (by simp [i2])
      rw [blk_i2, blk_i2] at this
      simpa [sub_eq_zero] using this
    · have := h (i3 nh ne ns hd k) (by simp [i3]; omega)
      rw [blk_i3, blk_i3] at this
      simpa [sub_eq_zero] using this
  · rintro ⟨hx, hv⟩ i hi
    rcases blocks_cases nh ne ns hd i with ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨j, rfl⟩
    · simp [i1] at hi; omega
    · rw [blk_i2, blk_i2, hx]; simp
    · rw [blk_i3, blk_i3, hv]; simp

lemma anchorVec_eq (ne nh ns : ℕ) (hd : nh + ne + ns = d) (U : GL (Fin d) (ZMod 2))
    (u' : Bits (Fin nh)) (v' : Bits (Fin ns)) (x : Bits (Fin ne)) (b : Bits (Fin d)) :
    anchorVec ne nh ns U u' v' (x, b) =
      if (∀ i, (Ui U *ᵥ b) (i2 nh ne ns hd i) = x i) ∧ (∀ k, (Ui U *ᵥ b) (i3 nh ne ns hd k) = v' k)
      then ((Real.sqrt 2 : ℂ) ^ (ne + nh))⁻¹ *
        sgn (∑ j, (Ui U *ᵥ b) (i1 nh ne ns hd j) * u' j) else 0 := by
  classical
  set c := Ui U *ᵥ b with hc
  have hs : Ui U *ᵥ (b - (U : Matrix (Fin d) (Fin d) (ZMod 2)) *ᵥ blk (nh := nh) (ns := ns) 0 x 0
      - anchorV nh ne ns U v') = c - blk (nh := nh) (ns := ns) 0 x 0 - blk (nh := nh) (ne := ne) 0 0 v' := by
    have : anchorV nh ne ns U v' = Um U *ᵥ blk (nh := nh) (ne := ne) 0 0 v' := rfl
    rw [this, Matrix.mulVec_sub, Matrix.mulVec_sub]
    have h2 : (U : Matrix (Fin d) (Fin d) (ZMod 2)) = Um U := rfl
    rw [h2, Ui_mulVec_Um, Ui_mulVec_Um]
  unfold anchorVec
  simp only
  have hmem : (b - (U : Matrix (Fin d) (Fin d) (ZMod 2)) *ᵥ blk (nh := nh) (ns := ns) 0 x 0
      - anchorV nh ne ns U v') ∈ anchorS nh U ↔
      (∀ i, c (i2 nh ne ns hd i) = x i) ∧ ∀ k, c (i3 nh ne ns hd k) = v' k := by
    unfold anchorS
    rw [mem_colSpan_iff, hs, ← sub_blk_mem nh ne ns hd]
    simp
  by_cases h : (∀ i, c (i2 nh ne ns hd i) = x i) ∧ ∀ k, c (i3 nh ne ns hd k) = v' k
  · rw [if_pos (hmem.2 h), if_pos h]
    congr 2
    unfold anchorU
    have hU : (((U⁻¹ : GL (Fin d) (ZMod 2)) : Matrix (Fin d) (Fin d) (ZMod 2))ᵀ) = (Ui U)ᵀ := rfl
    rw [hU, dot_transpose_mulVec, hs, dotProduct, sum_blocks nh ne ns hd]
    simp [blk_i1, blk_i2, blk_i3]
  · rw [if_neg (fun h' => h (hmem.1 h')), if_neg h]

end QubitTracking.Dev.F45
end

section
set_option autoImplicit false

open Matrix

namespace QubitTracking.Dev.F45

variable {d : ℕ}

/-- `c ↦ U c` as an equivalence -/
def mulVecEquiv (U : GL (Fin d) (ZMod 2)) : Bits (Fin d) ≃ Bits (Fin d) where
  toFun c := Um U *ᵥ c
  invFun b := Ui U *ᵥ b
  left_inv c := Ui_mulVec_Um U c
  right_inv b := Um_mulVec_Ui U b

lemma sgn_one : sgn (1 : ZMod 2) = -1 := by
  unfold sgn
  have : (1 : ZMod 2).val = 1 := rfl
  rw [this]; simp

lemma sgn_zero : sgn (0 : ZMod 2) = 1 := by
  unfold sgn
  have : (0 : ZMod 2).val = 0 := rfl
  rw [this]; simp

lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by revert a; decide

lemma sgn_add (a b : ZMod 2) : sgn (a + b) = sgn a * sgn b := by
  have h11 : (1 : ZMod 2) + 1 = 0 := rfl
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
    simp [h11, sgn_zero, sgn_one]

lemma sum_zero_of_flip (f : Bits (Fin d) → ℂ) (e : Bits (Fin d)) (h : ∀ c, f (c + e) = - f c) :
    ∑ c, f c = 0 := by
  have h1 : ∑ c, f (c + e) = ∑ c, f c :=
    Fintype.sum_equiv (Equiv.addRight e) (fun c => f (c + e)) f (fun c => rfl)
  have h2 : ∑ c, f (c + e) = - ∑ c, f c := by simp [h]
  have : (2 : ℂ) * ∑ c, f c = 0 := by linear_combination (-1 : ℂ) * h1 + h2
  simpa using this

lemma clause1 (ne nh ns : ℕ) (hd : nh + ne + ns = d) (U : GL (Fin d) (ZMod 2))
    (u' : Bits (Fin nh)) (v' : Bits (Fin ns)) (x : Bits (Fin ne)) (b : Bits (Fin d))
    (h : anchorVec ne nh ns U u' v' (x, b) ≠ 0) :
    b - anchorV nh ne ns U v' ∈ anchorT nh ne U := by
  rw [anchorVec_eq ne nh ns hd] at h
  have hc : (∀ i, (Ui U *ᵥ b) (i2 nh ne ns hd i) = x i) ∧ ∀ k, (Ui U *ᵥ b) (i3 nh ne ns hd k) = v' k := by
    by_contra hn; rw [if_neg hn] at h; exact h rfl
  unfold anchorT
  rw [mem_colSpan_iff]
  intro i hi
  have : anchorV nh ne ns U v' = Um U *ᵥ blk (nh := nh) (ne := ne) 0 0 v' := rfl
  rw [this, Matrix.mulVec_sub, Ui_mulVec_Um]
  rcases blocks_cases nh ne ns hd i with ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨j, rfl⟩
  · simp [i1] at hi; omega
  · simp [i2] at hi; omega
  · simp [blk_i3, hc.2 j]

lemma clause2 (ne nh ns : ℕ) (hd : nh + ne + ns = d) (U : GL (Fin d) (ZMod 2))
    (u' : Bits (Fin nh)) (v' : Bits (Fin ns)) (x : Bits (Fin ne)) (z : Bits (Fin d))
    (h : (∑ b, hadamard (Fin d) z b * anchorVec ne nh ns U u' v' (x, b)) ≠ 0) :
    z - anchorU nh ne ns U u' ∈ perp (anchorS nh U) := by
  classical
  by_contra hn
  apply h
  unfold anchorS at hn
  rw [mem_perp_colSpan_iff] at hn
  push_neg at hn
  obtain ⟨j, hj, hne⟩ := hn
  have hjk : ∃ k : Fin nh, j = i1 nh ne ns hd k := ⟨⟨j, hj⟩, Fin.ext rfl⟩
  obtain ⟨k, rfl⟩ := hjk
  set g := (Um U)ᵀ *ᵥ z with hg
  have hgk : g (i1 nh ne ns hd k) + u' k = 1 := by
    have : ((Um U)ᵀ *ᵥ (z - anchorU nh ne ns U u')) (i1 nh ne ns hd k) = g (i1 nh ne ns hd k) - u' k := by
      have h0 : anchorU nh ne ns U u' = (Ui U)ᵀ *ᵥ blk (nh := nh) (ne := ne) (ns := ns) u' 0 0 := rfl
      rw [Matrix.mulVec_sub, h0, Matrix.mulVec_mulVec, ← Matrix.transpose_mul, Ui_mul]
      simp [blk_i1]
      rfl
    rw [this] at hne
    revert hne; generalize g (i1 nh ne ns hd k) = a; generalize u' k = b
    revert a b; decide
  simp_rw [anchorVec_eq ne nh ns hd]
  rw [← (mulVecEquiv U).sum_comp]
  apply sum_zero_of_flip _ (Pi.single (i1 nh ne ns hd k) 1)
  intro c
  have hdot : ∀ c' : Bits (Fin d), z ⬝ᵥ (Um U *ᵥ c') = g ⬝ᵥ c' := by
    intro c'
    have := dot_transpose_mulVec ((Um U)ᵀ) z c'
    simpa [hg] using this
  set e : Bits (Fin d) := Pi.single (i1 nh ne ns hd k) 1 with he
  have hi1 : ∀ j : Fin nh, (c + e) (i1 nh ne ns hd j) = c (i1 nh ne ns hd j) + if j = k then 1 else 0 := by
    intro j
    simp only [he, Pi.add_apply, Pi.single_apply]
    congr 1
    by_cases hjk : j = k
    · subst hjk; simp
    · have : i1 nh ne ns hd j ≠ i1 nh ne ns hd k := by
        intro h'; apply hjk; apply Fin.ext; simpa [i1] using congrArg Fin.val h'
      simp [this, hjk]
  have hi2 : ∀ i, (c + e) (i2 nh ne ns hd i) = c (i2 nh ne ns hd i) := by
    intro i
    have : i2 nh ne ns hd i ≠ i1 nh ne ns hd k := by
      intro h'; have := congrArg Fin.val h'; simp [i1, i2] at this; omega
    simp [he, Pi.single_apply, this]
  have hi3 : ∀ i, (c + e) (i3 nh ne ns hd i) = c (i3 nh ne ns hd i) := by
    intro i
    have : i3 nh ne ns hd i ≠ i1 nh ne ns hd k := by
      intro h'; have := congrArg Fin.val h'; simp [i1, i3] at this; omega
    simp [he, Pi.single_apply, this]
  have hdotadd : g ⬝ᵥ (c + e) = g ⬝ᵥ c + g (i1 nh ne ns hd k) := by
    rw [dotProduct_add, he, dotProduct_single]; simp
  have hsum : ∑ j, (c + e) (i1 nh ne ns hd j) * u' j = (∑ j, c (i1 nh ne ns hd j) * u' j) + u' k := by
    simp [hi1, add_mul, Finset.sum_add_distrib, ite_mul]
  have hsg : sgn (g (i1 nh ne ns hd k)) * sgn (u' k) = -1 := by
    rw [← sgn_add, hgk, sgn_one]
  simp only [mulVecEquiv, Equiv.coe_fn_mk, Ui_mulVec_Um, hadamard, hdot, hdotadd, hi2, hi3, hsum]
  split_ifs with hc
  · rw [sgn_add, sgn_add]
    have : sgn (g ⬝ᵥ c) * sgn (g (i1 nh ne ns hd k)) * (sgn (∑ j, c (i1 nh ne ns hd j) * u' j) * sgn (u' k))
        = - (sgn (g ⬝ᵥ c) * sgn (∑ j, c (i1 nh ne ns hd j) * u' j)) := by
      linear_combination (sgn (g ⬝ᵥ c) * sgn (∑ j, c (i1 nh ne ns hd j) * u' j)) * hsg
    linear_combination ((Real.sqrt 2 : ℂ) ^ Fintype.card (Fin d))⁻¹ * ((Real.sqrt 2 : ℂ) ^ (ne + nh))⁻¹ * this
  · simp

end QubitTracking.Dev.F45
end

section
set_option autoImplicit false

open Matrix

namespace QubitTracking.Dev.F45

variable {d : ℕ}

/-- The block reversal permutation of `Fin d`: sends the right-hand block coordinates
`(ns, ne, nh)` to the left-hand `(nh, ne, ns)` coordinates. -/
def piF (nh ne ns : ℕ) (hd : nh + ne + ns = d) : Fin d ≃ Fin d where
  toFun j := ⟨if (j : ℕ) < ns then j + nh + ne else if (j : ℕ) < ns + ne then j - ns + nh else j - ns - ne,
    by have := j.isLt; split_ifs <;> omega⟩
  invFun i := ⟨if (i : ℕ) < nh then i + ns + ne else if (i : ℕ) < nh + ne then i - nh + ns else i - nh - ne,
    by have := i.isLt; split_ifs <;> omega⟩
  left_inv j := by
    apply Fin.ext
    have := j.isLt
    simp only
    split_ifs <;> omega
  right_inv i := by
    apply Fin.ext
    have := i.isLt
    simp only
    split_ifs <;> omega

lemma piF_i1 (nh ne ns : ℕ) (hd : nh + ne + ns = d) (hd' : ns + ne + nh = d) (j : Fin ns) :
    piF nh ne ns hd (i1 ns ne nh hd' j) = i3 nh ne ns hd j := by
  apply Fin.ext; have := j.isLt; simp [piF, i1, i3]; omega

lemma piF_i2 (nh ne ns : ℕ) (hd : nh + ne + ns = d) (hd' : ns + ne + nh = d) (j : Fin ne) :
    piF nh ne ns hd (i2 ns ne nh hd' j) = i2 nh ne ns hd j := by
  apply Fin.ext; have := j.isLt; simp [piF, i2]; omega

lemma piF_i3 (nh ne ns : ℕ) (hd : nh + ne + ns = d) (hd' : ns + ne + nh = d) (j : Fin nh) :
    piF nh ne ns hd (i3 ns ne nh hd' j) = i1 nh ne ns hd j := by
  apply Fin.ext; have := j.isLt; simp [piF, i3, i1]; split_ifs <;> omega

lemma piF_lt (nh ne ns : ℕ) (hd : nh + ne + ns = d) (j : Fin d) :
    ((j : ℕ) < ns + ne ↔ nh ≤ ((piF nh ne ns hd j : Fin d) : ℕ)) := by
  have := j.isLt; simp [piF]; split_ifs <;> omega

lemma piF_lt' (nh ne ns : ℕ) (hd : nh + ne + ns = d) (j : Fin d) :
    ((j : ℕ) < ns ↔ nh + ne ≤ ((piF nh ne ns hd j : Fin d) : ℕ)) := by
  have := j.isLt; simp [piF]; split_ifs <;> omega

/-- the matrix of `U''` -/
def Mm (U : GL (Fin d) (ZMod 2)) (π : Fin d ≃ Fin d) : Matrix (Fin d) (Fin d) (ZMod 2) :=
  fun i j => Ui U (π j) i

def Mi (U : GL (Fin d) (ZMod 2)) (π : Fin d ≃ Fin d) : Matrix (Fin d) (Fin d) (ZMod 2) :=
  fun j l => Um U l (π j)

lemma Mm_mul_Mi (U : GL (Fin d) (ZMod 2)) (π : Fin d ≃ Fin d) : Mm U π * Mi U π = 1 := by
  ext i l
  rw [Matrix.mul_apply]
  calc ∑ j, Mm U π i j * Mi U π j l = ∑ j, Ui U (π j) i * Um U l (π j) := rfl
    _ = ∑ k, Ui U k i * Um U l k := π.sum_comp (fun k => Ui U k i * Um U l k)
    _ = ∑ k, Um U l k * Ui U k i := Finset.sum_congr rfl (fun k _ => mul_comm _ _)
    _ = (Um U * Ui U) l i := (Matrix.mul_apply).symm
    _ = (1 : Matrix (Fin d) (Fin d) (ZMod 2)) i l := by
      rw [Um_mul]; simp [Matrix.one_apply, eq_comm]

lemma Mi_mul_Mm (U : GL (Fin d) (ZMod 2)) (π : Fin d ≃ Fin d) : Mi U π * Mm U π = 1 := by
  ext j j'
  rw [Matrix.mul_apply]
  calc ∑ i, Mi U π j i * Mm U π i j' = ∑ i, Um U i (π j) * Ui U (π j') i := rfl
    _ = ∑ i, Ui U (π j') i * Um U i (π j) := Finset.sum_congr rfl (fun k _ => mul_comm _ _)
    _ = (Ui U * Um U) (π j') (π j) := (Matrix.mul_apply).symm
    _ = (1 : Matrix (Fin d) (Fin d) (ZMod 2)) j j' := by
      rw [Ui_mul]
      by_cases hj : j = j'
      · subst hj; simp
      · have : π j' ≠ π j := fun h' => hj (π.injective h').symm
        simp [Matrix.one_apply, this, hj]

/-- `U''` of the duality -/
def U2 (U : GL (Fin d) (ZMod 2)) (π : Fin d ≃ Fin d) : GL (Fin d) (ZMod 2) :=
  ⟨Mm U π, Mi U π, Mm_mul_Mi U π, Mi_mul_Mm U π⟩

lemma Um_U2 (U : GL (Fin d) (ZMod 2)) (π : Fin d ≃ Fin d) : Um (U2 U π) = Mm U π := rfl
lemma Ui_U2 (U : GL (Fin d) (ZMod 2)) (π : Fin d ≃ Fin d) : Ui (U2 U π) = Mi U π := rfl

lemma U2_apply_T (U : GL (Fin d) (ZMod 2)) (π : Fin d ≃ Fin d) (z : Bits (Fin d)) (j : Fin d) :
    ((Um (U2 U π))ᵀ *ᵥ z) j = (Ui U *ᵥ z) (π j) := by
  simp [Um_U2, Mm, Matrix.mulVec, dotProduct, mul_comm]

lemma U2_injective (π : Fin d ≃ Fin d) : Function.Injective (fun U : GL (Fin d) (ZMod 2) => U2 U π) := by
  intro U1 U2' h
  have h1 : Mm U1 π = Mm U2' π := congrArg (fun V => Um V) h
  have h2 : Ui U1 = Ui U2' := by
    ext k i
    have := congrFun (congrFun h1 i) (π.symm k)
    simpa [Mm] using this
  have h3 : U1⁻¹ = U2'⁻¹ := Units.ext h2
  exact inv_injective h3

section
variable (nh ne ns : ℕ) (hd : nh + ne + ns = d) (hd' : ns + ne + nh = d)

lemma T1 (U : GL (Fin d) (ZMod 2)) :
    perp (anchorT ns ne (U2 U (piF nh ne ns hd))) = anchorS nh U := by
  ext z
  unfold anchorT anchorS
  rw [mem_perp_colSpan_iff, mem_colSpan_iff]
  simp only [U2_apply_T]
  constructor
  · intro h i hi
    obtain ⟨j, rfl⟩ := (piF nh ne ns hd).surjective i
    exact h j (by rwa [piF_lt nh ne ns hd j])
  · intro h j hj
    exact h _ ((piF_lt nh ne ns hd j).1 hj)

lemma T2 (U : GL (Fin d) (ZMod 2)) :
    perp (anchorS ns (U2 U (piF nh ne ns hd))) = anchorT nh ne U := by
  ext z
  unfold anchorT anchorS
  rw [mem_perp_colSpan_iff, mem_colSpan_iff]
  simp only [U2_apply_T]
  constructor
  · intro h i hi
    obtain ⟨j, rfl⟩ := (piF nh ne ns hd).surjective i
    exact h j (by rwa [piF_lt' nh ne ns hd j])
  · intro h j hj
    exact h _ ((piF_lt' nh ne ns hd j).1 hj)

lemma T3 (U : GL (Fin d) (ZMod 2)) (u' : Bits (Fin nh)) :
    anchorV ns ne nh (U2 U (piF nh ne ns hd)) u' = anchorU nh ne ns U u' := by
  ext i
  have hd' : ns + ne + nh = d := by omega
  have h0 : anchorV ns ne nh (U2 U (piF nh ne ns hd)) u' =
      Um (U2 U (piF nh ne ns hd)) *ᵥ blk (nh := ns) (ne := ne) 0 0 u' := rfl
  have h1 : anchorU nh ne ns U u' = (Ui U)ᵀ *ᵥ blk (nh := nh) (ne := ne) (ns := ns) u' 0 0 := rfl
  rw [h0, h1, Um_U2]
  simp only [Matrix.mulVec, dotProduct]
  rw [sum_blocks ns ne nh hd', sum_blocks nh ne ns hd]
  simp only [Mm, blk_i1, blk_i2, blk_i3, Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add,
    piF_i3 nh ne ns hd hd', Matrix.transpose_apply]
  simp [mul_comm]

lemma T4 (U : GL (Fin d) (ZMod 2)) (v' : Bits (Fin ns)) :
    anchorU ns ne nh (U2 U (piF nh ne ns hd)) v' = anchorV nh ne ns U v' := by
  ext i
  have hd' : ns + ne + nh = d := by omega
  have h0 : anchorU ns ne nh (U2 U (piF nh ne ns hd)) v' =
      (Ui (U2 U (piF nh ne ns hd)))ᵀ *ᵥ blk (nh := ns) (ne := ne) (ns := nh) v' 0 0 := rfl
  have h1 : anchorV nh ne ns U v' = Um U *ᵥ blk (nh := nh) (ne := ne) 0 0 v' := rfl
  rw [h0, h1, Ui_U2]
  simp only [Matrix.mulVec, dotProduct]
  rw [sum_blocks ns ne nh hd', sum_blocks nh ne ns hd]
  simp only [Mi, blk_i1, blk_i2, blk_i3, Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add,
    piF_i1 nh ne ns hd hd', Matrix.transpose_apply, add_zero]

end

end QubitTracking.Dev.F45
end

section
set_option autoImplicit false

open Matrix

namespace QubitTracking.Dev.F45

variable {d : ℕ}

lemma card_bits (n : ℕ) : (Fintype.card (Bits (Fin n)) : ℂ) = 2 ^ n := by
  simp [Fintype.card_fun, ZMod.card]

lemma zmod2_add_eq_zero (a b : ZMod 2) : a + b = 0 ↔ a = b := by
  revert a b; decide

lemma char_sum (n : ℕ) (a : Bits (Fin n)) :
    ∑ p : Bits (Fin n), sgn (a ⬝ᵥ p) = if a = 0 then (2 : ℂ) ^ n else 0 := by
  classical
  by_cases ha : a = 0
  · subst ha; simp [sgn_zero, card_bits]
  · rw [if_neg ha]
    obtain ⟨k, hk⟩ : ∃ k, a k ≠ 0 := by
      by_contra h; push Not at h; exact ha (funext h)
    have hk1 : a k = 1 := by rcases zmod2_cases (a k) with h | h; exact absurd h hk; exact h
    apply sum_zero_of_flip _ (Pi.single k 1)
    intro p
    rw [dotProduct_add, dotProduct_single, hk1, sgn_add]
    simp [sgn_one]

/-- block vectors as an equivalence -/
def blkEquiv (a b c : ℕ) (hd : a + b + c = d) :
    Bits (Fin a) × Bits (Fin b) × Bits (Fin c) ≃ Bits (Fin d) where
  toFun p := blk (d := d) p.1 p.2.1 p.2.2
  invFun v := (fun j => v (i1 a b c hd j), fun j => v (i2 a b c hd j), fun j => v (i3 a b c hd j))
  left_inv p := by
    obtain ⟨p1, p2, p3⟩ := p
    simp [blk_i1, blk_i2, blk_i3]
  right_inv v := by
    ext i
    rcases blocks_cases a b c hd i with ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨j, rfl⟩
    · simp [blk_i1]
    · simp [blk_i2]
    · simp [blk_i3]


lemma kron_apply (ne : ℕ) (ψ : Bits (Fin ne) × Bits (Fin d) → ℂ) (x : Bits (Fin ne)) (b : Bits (Fin d)) :
    (kroneckerMap (· * ·) (hadamard (Fin ne)) (hadamard (Fin d)) *ᵥ ψ) (x, b) =
      ∑ z : Bits (Fin ne), ∑ w : Bits (Fin d), hadamard (Fin ne) x z * hadamard (Fin d) b w * ψ (z, w) := by
  simp only [Matrix.mulVec, dotProduct, kroneckerMap_apply, Fintype.sum_prod_type]

lemma T5 (ne nh ns : ℕ) (hd : nh + ne + ns = d) (U : GL (Fin d) (ZMod 2))
    (u' : Bits (Fin nh)) (v' : Bits (Fin ns)) (x : Bits (Fin ne)) (b : Bits (Fin d)) :
    (kroneckerMap (· * ·) (hadamard (Fin ne)) (hadamard (Fin d)) *ᵥ
        anchorVec ne ns nh (U2 U (piF nh ne ns hd)) v' u') (x, b) =
      anchorVec ne nh ns U u' v' (x, b) := by
  classical
  have hd' : ns + ne + nh = d := by omega
  set π := piF nh ne ns hd with hπ
  set U'' := U2 U π with hU''
  set c := Ui U *ᵥ b with hc
  rw [kron_apply, anchorVec_eq ne nh ns hd]
  -- reindex the inner sum
  have step1 : ∀ z : Bits (Fin ne), ∑ w : Bits (Fin d), hadamard (Fin ne) x z * hadamard (Fin d) b w *
      anchorVec ne ns nh U'' v' u' (z, w) =
      ∑ pqr : Bits (Fin ns) × Bits (Fin ne) × Bits (Fin nh),
        hadamard (Fin ne) x z * hadamard (Fin d) b (Um U'' *ᵥ blk (d := d) pqr.1 pqr.2.1 pqr.2.2) *
          anchorVec ne ns nh U'' v' u' (z, Um U'' *ᵥ blk (d := d) pqr.1 pqr.2.1 pqr.2.2) := by
    intro z
    exact ((blkEquiv ns ne nh hd').trans (mulVecEquiv U'')).sum_comp
      (fun w => hadamard (Fin ne) x z * hadamard (Fin d) b w * anchorVec ne ns nh U'' v' u' (z, w)) |>.symm
  simp_rw [step1]
  rw [Finset.sum_comm]
  have hψ : ∀ (z : Bits (Fin ne)) (p : Bits (Fin ns)) (q : Bits (Fin ne)) (r : Bits (Fin nh)),
      anchorVec ne ns nh U'' v' u' (z, Um U'' *ᵥ blk (d := d) p q r) =
        if q = z ∧ r = u' then ((Real.sqrt 2 : ℂ) ^ (ne + ns))⁻¹ * sgn (p ⬝ᵥ v') else 0 := by
    intro z p q r
    rw [anchorVec_eq ne ns nh hd', Ui_mulVec_Um]
    simp only [blk_i1, blk_i2, blk_i3]
    by_cases h : q = z ∧ r = u'
    · rw [if_pos h, if_pos (by exact ⟨fun i => by rw [h.1], fun k => by rw [h.2]⟩)]; rfl
    · rw [if_neg h, if_neg]
      rintro ⟨h1, h2⟩
      exact h ⟨funext h1, funext h2⟩
  have hz : ∀ (p : Bits (Fin ns)) (q : Bits (Fin ne)) (r : Bits (Fin nh)),
      ∑ z : Bits (Fin ne), hadamard (Fin ne) x z * hadamard (Fin d) b (Um U'' *ᵥ blk (d := d) p q r) *
          anchorVec ne ns nh U'' v' u' (z, Um U'' *ᵥ blk (d := d) p q r) =
        if r = u' then hadamard (Fin ne) x q * hadamard (Fin d) b (Um U'' *ᵥ blk (d := d) p q r) *
          (((Real.sqrt 2 : ℂ) ^ (ne + ns))⁻¹ * sgn (p ⬝ᵥ v')) else 0 := by
    intro p q r
    simp_rw [hψ]
    rw [Finset.sum_eq_single q]
    · by_cases hr : r = u' <;> simp [hr]
    · intro z _ hzq
      have : ¬ (q = z) := fun h => hzq h.symm
      simp [this]
    · intro h; exact absurd (Finset.mem_univ q) h
  simp_rw [hz]
  simp only [Fintype.sum_prod_type, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  set cl : Bits (Fin ns) := fun j => c (i3 nh ne ns hd j) with hcl
  set cm : Bits (Fin ne) := fun j => c (i2 nh ne ns hd j) with hcm
  set cf : Bits (Fin nh) := fun j => c (i1 nh ne ns hd j) with hcf
  have hb : ∀ (p : Bits (Fin ns)) (q : Bits (Fin ne)),
      b ⬝ᵥ (Um U'' *ᵥ blk (d := d) p q u') = cl ⬝ᵥ p + cm ⬝ᵥ q + cf ⬝ᵥ u' := by
    intro p q
    have := dot_transpose_mulVec ((Um U'')ᵀ) b (blk (d := d) p q u')
    rw [Matrix.transpose_transpose] at this
    rw [this]
    simp only [dotProduct]
    rw [sum_blocks ns ne nh hd']
    simp only [U2_apply_T, blk_i1, blk_i2, blk_i3, hU'', hπ, piF_i1 nh ne ns hd hd',
      piF_i2 nh ne ns hd hd', piF_i3 nh ne ns hd hd', hcl, hcm, hcf, hc]
  have hr2 : ((Real.sqrt 2 : ℂ)) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; simp
  have hr0 : ((Real.sqrt 2 : ℂ)) ≠ 0 := by
    have : (Real.sqrt 2) ≠ 0 := by positivity
    exact_mod_cast this
  have hconst : (((Real.sqrt 2 : ℂ)) ^ ne)⁻¹ * (((Real.sqrt 2 : ℂ)) ^ d)⁻¹ *
      (((Real.sqrt 2 : ℂ)) ^ (ne + ns))⁻¹ * (2 : ℂ) ^ ns * (2 : ℂ) ^ ne =
      (((Real.sqrt 2 : ℂ)) ^ (ne + nh))⁻¹ := by
    rw [← hd, ← hr2, ← pow_mul, ← pow_mul]
    field_simp
    ring
  have hterm : ∀ (p : Bits (Fin ns)) (q : Bits (Fin ne)),
      hadamard (Fin ne) x q * hadamard (Fin d) b (Um U'' *ᵥ blk (d := d) p q u') *
          (((Real.sqrt 2 : ℂ) ^ (ne + ns))⁻¹ * sgn (p ⬝ᵥ v')) =
      ((((Real.sqrt 2 : ℂ)) ^ ne)⁻¹ * (((Real.sqrt 2 : ℂ)) ^ d)⁻¹ *
          (((Real.sqrt 2 : ℂ)) ^ (ne + ns))⁻¹ * sgn (cf ⬝ᵥ u')) *
        ((sgn (cl ⬝ᵥ p) * sgn (p ⬝ᵥ v')) * (sgn (x ⬝ᵥ q) * sgn (cm ⬝ᵥ q))) := by
    intro p q
    simp only [hadamard, Fintype.card_fin, hb, sgn_add]
    ring
  simp_rw [hterm]
  have hfac : ∀ (K : ℂ) (A : Bits (Fin ns) → ℂ) (B : Bits (Fin ne) → ℂ),
      ∑ p, ∑ q, K * (A p * B q) = K * ((∑ p, A p) * (∑ q, B q)) := by
    intro K A B
    rw [Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    rw [Finset.mul_sum]
  refine (hfac _ (fun p => sgn (cl ⬝ᵥ p) * sgn (p ⬝ᵥ v')) (fun q => sgn (x ⬝ᵥ q) * sgn (cm ⬝ᵥ q))).trans ?_
  have hA : ∑ p : Bits (Fin ns), sgn (cl ⬝ᵥ p) * sgn (p ⬝ᵥ v') = if cl = v' then (2 : ℂ) ^ ns else 0 := by
    have : ∀ p : Bits (Fin ns), sgn (cl ⬝ᵥ p) * sgn (p ⬝ᵥ v') = sgn ((cl + v') ⬝ᵥ p) := by
      intro p
      rw [add_dotProduct, sgn_add, dotProduct_comm p v']
    simp_rw [this]
    rw [char_sum]
    have h2 : cl + v' = 0 ↔ cl = v' := by
      constructor
      · intro h; funext j; exact (zmod2_add_eq_zero _ _).1 (congrFun h j)
      · intro h; funext j; exact (zmod2_add_eq_zero _ _).2 (congrFun h j)
    simp only [h2]
  have hB : ∑ q : Bits (Fin ne), sgn (x ⬝ᵥ q) * sgn (cm ⬝ᵥ q) = if cm = x then (2 : ℂ) ^ ne else 0 := by
    have : ∀ q : Bits (Fin ne), sgn (x ⬝ᵥ q) * sgn (cm ⬝ᵥ q) = sgn ((x + cm) ⬝ᵥ q) := by
      intro q
      rw [add_dotProduct, sgn_add]
    simp_rw [this]
    rw [char_sum]
    have h2 : x + cm = 0 ↔ cm = x := by
      constructor
      · intro h; funext j; exact ((zmod2_add_eq_zero _ _).1 (congrFun h j)).symm
      · intro h; funext j; exact (zmod2_add_eq_zero _ _).2 (congrFun h j).symm
    simp only [h2]
  rw [hA, hB]
  have hcond : ((∀ (i : Fin ne), (Ui U *ᵥ b) (i2 nh ne ns hd i) = x i) ∧
      ∀ (k : Fin ns), (Ui U *ᵥ b) (i3 nh ne ns hd k) = v' k) ↔ (cm = x ∧ cl = v') := by
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨funext h1, funext h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨fun i => congrFun h1 i, fun k => congrFun h2 k⟩
  by_cases h1 : cm = x
  · by_cases h2 : cl = v'
    · rw [if_pos (hcond.2 ⟨h1, h2⟩), if_pos h1, if_pos h2, ← hconst]
      show _ = _ * sgn (cf ⬝ᵥ u')
      ring
    · rw [if_neg (fun h => h2 (hcond.1 h).2), if_neg h2]; simp
  · rw [if_neg (fun h => h1 (hcond.1 h).1), if_neg h1]; simp

end QubitTracking.Dev.F45
end

section
set_option autoImplicit false

open Matrix

namespace QubitTracking

open Dev.F45 in
theorem chk_fact_4_5 (ne nh ns d : ℕ) (hd : nh + ne + ns = d) :
    (∀ (U : GL (Fin d) (ZMod 2)) (u' : Bits (Fin nh)) (v' : Bits (Fin ns)) (x : Bits (Fin ne))
        (b : Bits (Fin d)),
        anchorVec ne nh ns U u' v' (x, b) ≠ 0 → b - anchorV nh ne ns U v' ∈ anchorT nh ne U) ∧
    (∀ (U : GL (Fin d) (ZMod 2)) (u' : Bits (Fin nh)) (v' : Bits (Fin ns)) (x : Bits (Fin ne))
        (z : Bits (Fin d)),
        (∑ b, hadamard (Fin d) z b * anchorVec ne nh ns U u' v' (x, b)) ≠ 0 →
          z - anchorU nh ne ns U u' ∈ perp (anchorS nh U)) ∧
    (∀ F : Submodule (ZMod 2) (Bits (Fin d)) × Submodule (ZMod 2) (Bits (Fin d)) × Bits (Fin d) ×
        Bits (Fin d) × Matrix (Bits (Fin ne) × Bits (Fin d)) (Bits (Fin ne) × Bits (Fin d)) ℂ → ℝ,
      avg (fun ω : GL (Fin d) (ZMod 2) × Bits (Fin nh) × Bits (Fin ns) =>
          F (anchorS nh ω.1, anchorT nh ne ω.1, anchorU nh ne ns ω.1 ω.2.1,
            anchorV nh ne ns ω.1 ω.2.2, proj (anchorVec ne nh ns ω.1 ω.2.1 ω.2.2))) =
        avg (fun ω : GL (Fin d) (ZMod 2) × Bits (Fin ns) × Bits (Fin nh) =>
          F (perp (anchorT ns ne ω.1), perp (anchorS ns ω.1), anchorV ns ne nh ω.1 ω.2.2,
            anchorU ns ne nh ω.1 ω.2.1,
            proj (kroneckerMap (· * ·) (hadamard (Fin ne)) (hadamard (Fin d)) *ᵥ
              anchorVec ne ns nh ω.1 ω.2.1 ω.2.2)))) := by
  refine ⟨fun U u' v' x b h => clause1 ne nh ns hd U u' v' x b h,
    fun U u' v' x z h => clause2 ne nh ns hd U u' v' x z h, ?_⟩
  intro F
  classical
  let φ : GL (Fin d) (ZMod 2) × Bits (Fin nh) × Bits (Fin ns) →
      GL (Fin d) (ZMod 2) × Bits (Fin ns) × Bits (Fin nh) :=
    fun ω => (U2 ω.1 (piF nh ne ns hd), ω.2.2, ω.2.1)
  have hinj : Function.Injective φ := by
    rintro ⟨U1, a1, b1⟩ ⟨U2', a2, b2⟩ h
    simp only [φ, Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3⟩ := h
    have := U2_injective (piF nh ne ns hd) h1
    subst this; subst h2; subst h3; rfl
  have hcard : Fintype.card (GL (Fin d) (ZMod 2) × Bits (Fin nh) × Bits (Fin ns)) =
      Fintype.card (GL (Fin d) (ZMod 2) × Bits (Fin ns) × Bits (Fin nh)) := by
    simp only [Fintype.card_prod]; ring
  have hbij : Function.Bijective φ := (Fintype.bijective_iff_injective_and_card φ).2 ⟨hinj, hcard⟩
  unfold avg
  rw [← hcard, ← hbij.sum_comp]
  congr 1
  refine Finset.sum_congr rfl (fun ω _ => ?_)
  obtain ⟨U, u', v'⟩ := ω
  have hvec : kroneckerMap (· * ·) (hadamard (Fin ne)) (hadamard (Fin d)) *ᵥ
      anchorVec ne ns nh (U2 U (piF nh ne ns hd)) v' u' = anchorVec ne nh ns U u' v' := by
    funext p; obtain ⟨x, b⟩ := p
    exact T5 ne nh ns hd U u' v' x b
  show F _ = F _
  simp only [φ]
  rw [T1 nh ne ns hd, T2 nh ne ns hd, T3 nh ne ns hd, T4 nh ne ns hd, hvec]

end QubitTracking
end

theorem solution : type_of% @QubitTracking.chk_fact_4_5 := @QubitTracking.chk_fact_4_5
