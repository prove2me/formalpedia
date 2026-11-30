-- Prove2me | solution 1 for IDPDilation.theorem_21_strong_duality
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:25:49.054451+00:00
-- url     : https://prove2.me/submissions/270b3bf7-df16-4e5f-8c4a-96c8a4437b08

import Mathlib
import Theorems.hex_8a.hex_2f.Thm_LP_strong_duality_matrix

open Matrix

lemma sd_wd {mR k nR : ℕ} (X : Matrix (Fin mR) (Fin nR) ℝ)
    (Y : Matrix (Fin k) (Fin nR) ℝ) (bR : Fin mR → ℝ) (uR c : Fin nR → ℝ)
    (y : Fin k → ℝ) (x : Fin nR → ℝ) (hX : X.mulVec x = bR) (hY : Y.mulVec x = y)
    (h0 : 0 ≤ x) (hu : x ≤ uR) (zX : Fin mR → ℝ) (zY : Fin k → ℝ) (zu : Fin nR → ℝ)
    (hzu : zu ≤ 0) (hP : X.transpose.mulVec zX + Y.transpose.mulVec zY + zu ≤ c) :
    bR ⬝ᵥ zX + y ⬝ᵥ zY + uR ⬝ᵥ zu ≤ c ⬝ᵥ x := by
  have e1 : bR ⬝ᵥ zX = x ⬝ᵥ X.transpose.mulVec zX := by
    rw [← hX, Matrix.mulVec_transpose, dotProduct_comm, Matrix.dotProduct_mulVec,
      dotProduct_comm]
  have e2 : y ⬝ᵥ zY = x ⬝ᵥ Y.transpose.mulVec zY := by
    rw [← hY, Matrix.mulVec_transpose, dotProduct_comm, Matrix.dotProduct_mulVec,
      dotProduct_comm]
  rw [e1, e2]
  have key : x ⬝ᵥ X.transpose.mulVec zX + x ⬝ᵥ Y.transpose.mulVec zY + uR ⬝ᵥ zu =
      x ⬝ᵥ (X.transpose.mulVec zX + Y.transpose.mulVec zY + zu) + (uR - x) ⬝ᵥ zu := by
    simp only [dotProduct_add, sub_dotProduct]
    ring
  rw [key]
  have t1 : x ⬝ᵥ (X.transpose.mulVec zX + Y.transpose.mulVec zY + zu) ≤ x ⬝ᵥ c := by
    unfold dotProduct
    exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hP j) (h0 j)
  have t2 : (uR - x) ⬝ᵥ zu ≤ 0 := by
    unfold dotProduct
    apply Finset.sum_nonpos
    intro j _
    have a := hu j
    have b := hzu j
    simp only [Pi.sub_apply, Pi.zero_apply] at a b ⊢
    exact mul_nonpos_of_nonneg_of_nonpos (by linarith) b
  rw [dotProduct_comm c x]
  linarith

theorem solution {mR k nR : ℕ} (X : Matrix (Fin mR) (Fin nR) ℝ)
    (Y : Matrix (Fin k) (Fin nR) ℝ) (bR : Fin mR → ℝ) (uR c : Fin nR → ℝ) (y : Fin k → ℝ)
    (hfeas : ∃ x : Fin nR → ℝ, X.mulVec x = bR ∧ Y.mulVec x = y ∧ 0 ≤ x ∧ x ≤ uR)
    (hP : ∃ (zX : Fin mR → ℝ) (zY : Fin k → ℝ) (zu : Fin nR → ℝ),
      zu ≤ 0 ∧ X.transpose.mulVec zX + Y.transpose.mulVec zY + zu ≤ c) :
    ∃ (x : Fin nR → ℝ) (zX : Fin mR → ℝ) (zY : Fin k → ℝ) (zu : Fin nR → ℝ),
      (X.mulVec x = bR ∧ Y.mulVec x = y ∧ 0 ≤ x ∧ x ≤ uR) ∧
      (zu ≤ 0 ∧ X.transpose.mulVec zX + Y.transpose.mulVec zY + zu ≤ c) ∧
      c ⬝ᵥ x = bR ⬝ᵥ zX + y ⬝ᵥ zY + uR ⬝ᵥ zu ∧
      (∀ x' : Fin nR → ℝ, X.mulVec x' = bR → Y.mulVec x' = y → 0 ≤ x' → x' ≤ uR →
        c ⬝ᵥ x ≤ c ⬝ᵥ x') ∧
      (∀ (zX' : Fin mR → ℝ) (zY' : Fin k → ℝ) (zu' : Fin nR → ℝ), zu' ≤ 0 →
        X.transpose.mulVec zX' + Y.transpose.mulVec zY' + zu' ≤ c →
        bR ⬝ᵥ zX' + y ⬝ᵥ zY' + uR ⬝ᵥ zu' ≤ bR ⬝ᵥ zX + y ⬝ᵥ zY + uR ⬝ᵥ zu) := by
  obtain ⟨x0, hx0X, hx0Y, hx00, hx0u⟩ := hfeas
  obtain ⟨zX0, zY0, zu0, hzu0, hP0⟩ := hP
  let A : Matrix (((Fin mR ⊕ Fin mR) ⊕ (Fin k ⊕ Fin k)) ⊕ (Fin nR ⊕ Fin nR)) (Fin nR) ℝ :=
    fun q j => match q with
      | Sum.inl (Sum.inl (Sum.inl i)) => X i j
      | Sum.inl (Sum.inl (Sum.inr i)) => -X i j
      | Sum.inl (Sum.inr (Sum.inl i)) => Y i j
      | Sum.inl (Sum.inr (Sum.inr i)) => -Y i j
      | Sum.inr (Sum.inl i) => if i = j then -1 else 0
      | Sum.inr (Sum.inr i) => if i = j then 1 else 0
  let b : (((Fin mR ⊕ Fin mR) ⊕ (Fin k ⊕ Fin k)) ⊕ (Fin nR ⊕ Fin nR)) → ℝ :=
    Sum.elim (Sum.elim (Sum.elim bR (-bR)) (Sum.elim y (-y))) (Sum.elim 0 uR)
  have hAx : ∀ x : Fin nR → ℝ, A *ᵥ x = Sum.elim (Sum.elim (Sum.elim (X *ᵥ x) (-(X *ᵥ x)))
      (Sum.elim (Y *ᵥ x) (-(Y *ᵥ x)))) (Sum.elim (-x) x) := by
    intro x
    funext q
    rcases q with ((i | i) | (i | i)) | (i | i) <;> simp [A, Matrix.mulVec, dotProduct]
  have hATp : ∀ p : (((Fin mR ⊕ Fin mR) ⊕ (Fin k ⊕ Fin k)) ⊕ (Fin nR ⊕ Fin nR)) → ℝ,
      Aᵀ *ᵥ p = Xᵀ *ᵥ (fun i => p (Sum.inl (Sum.inl (Sum.inl i))))
        - Xᵀ *ᵥ (fun i => p (Sum.inl (Sum.inl (Sum.inr i))))
        + Yᵀ *ᵥ (fun i => p (Sum.inl (Sum.inr (Sum.inl i))))
        - Yᵀ *ᵥ (fun i => p (Sum.inl (Sum.inr (Sum.inr i))))
        - (fun i => p (Sum.inr (Sum.inl i))) + (fun i => p (Sum.inr (Sum.inr i))) := by
    intro p
    rw [Matrix.mulVec_transpose]
    funext j
    simp only [Matrix.vecMul, dotProduct, Fintype.sum_sum_type, A, Pi.add_apply, Pi.sub_apply,
      Matrix.mulVec_transpose]
    simp [mul_comm]
    ring
  have hfeasA : ∀ x : Fin nR → ℝ, A *ᵥ x ≤ b ↔
      (X.mulVec x = bR ∧ Y.mulVec x = y ∧ 0 ≤ x ∧ x ≤ uR) := by
    intro x
    rw [hAx]
    simp only [b, Sum.elim_le_elim_iff, neg_le_neg_iff, neg_nonpos]
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5, h6⟩
      exact ⟨le_antisymm h1 h2, le_antisymm h3 h4, h5, h6⟩
    · rintro ⟨h1, h2, h5, h6⟩
      exact ⟨⟨⟨h1.le, h1.ge⟩, h2.le, h2.ge⟩, h5, h6⟩
  -- a dual feasible point from (zX0, zY0, zu0)
  let p0 : (((Fin mR ⊕ Fin mR) ⊕ (Fin k ⊕ Fin k)) ⊕ (Fin nR ⊕ Fin nR)) → ℝ :=
    Sum.elim (Sum.elim (Sum.elim (fun i => max (-zX0 i) 0) (fun i => max (zX0 i) 0))
      (Sum.elim (fun i => max (-zY0 i) 0) (fun i => max (zY0 i) 0)))
      (Sum.elim (c - (Xᵀ *ᵥ zX0 + Yᵀ *ᵥ zY0 + zu0)) (-zu0))
  have hp0 : 0 ≤ p0 := by
    intro q
    rcases q with ((i | i) | (i | i)) | (i | i)
    · exact le_max_right _ _
    · exact le_max_right _ _
    · exact le_max_right _ _
    · exact le_max_right _ _
    · have := hP0 i
      simp only [p0, Sum.elim_inr, Sum.elim_inl, Pi.sub_apply, Pi.zero_apply]
      linarith
    · have := hzu0 i
      simp only [p0, Sum.elim_inr, Pi.neg_apply, Pi.zero_apply]
      simp only [Pi.zero_apply] at this
      linarith
  have hp0A : Aᵀ *ᵥ p0 = -c := by
    rw [hATp]
    have e1 : Xᵀ *ᵥ (fun i => max (-zX0 i) 0) - Xᵀ *ᵥ (fun i => max (zX0 i) 0) = -(Xᵀ *ᵥ zX0) := by
      rw [← Matrix.mulVec_sub, ← Matrix.mulVec_neg]
      congr 1
      funext i
      simp only [Pi.sub_apply, Pi.neg_apply]
      have := max_zero_sub_max_neg_zero_eq_self (zX0 i)
      linarith
    have e2 : Yᵀ *ᵥ (fun i => max (-zY0 i) 0) - Yᵀ *ᵥ (fun i => max (zY0 i) 0) = -(Yᵀ *ᵥ zY0) := by
      rw [← Matrix.mulVec_sub, ← Matrix.mulVec_neg]
      congr 1
      funext i
      simp only [Pi.sub_apply, Pi.neg_apply]
      have := max_zero_sub_max_neg_zero_eq_self (zY0 i)
      linarith
    funext j
    have h1 := congrFun e1 j
    have h2 := congrFun e2 j
    simp only [p0, Sum.elim_inl, Sum.elim_inr, Pi.add_apply, Pi.sub_apply, Pi.neg_apply] at h1 h2 ⊢
    linarith
  obtain ⟨x, p, hx, hp, hpA, heq, hopt⟩ :=
    LP.strong_duality_matrix A b (-c) ⟨x0, (hfeasA x0).2 ⟨hx0X, hx0Y, hx00, hx0u⟩⟩ ⟨p0, hp0, hp0A⟩
  obtain ⟨hxX, hxY, hx0, hxu⟩ := (hfeasA x).1 hx
  set p1 : Fin mR → ℝ := fun i => p (Sum.inl (Sum.inl (Sum.inl i)))
  set p2 : Fin mR → ℝ := fun i => p (Sum.inl (Sum.inl (Sum.inr i)))
  set p3 : Fin k → ℝ := fun i => p (Sum.inl (Sum.inr (Sum.inl i)))
  set p4 : Fin k → ℝ := fun i => p (Sum.inl (Sum.inr (Sum.inr i)))
  set p5 : Fin nR → ℝ := fun i => p (Sum.inr (Sum.inl i))
  set p6 : Fin nR → ℝ := fun i => p (Sum.inr (Sum.inr i))
  have hPz : Xᵀ *ᵥ (p2 - p1) + Yᵀ *ᵥ (p4 - p3) + (-p6) = c - p5 := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_sub]
    rw [hATp] at hpA
    funext j
    have := congrFun hpA j
    simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply] at this ⊢
    linarith
  have hval : c ⬝ᵥ x = bR ⬝ᵥ (p2 - p1) + y ⬝ᵥ (p4 - p3) + uR ⬝ᵥ (-p6) := by
    have h := heq
    simp only [b, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      Pi.neg_apply, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero] at h
    simp only [dotProduct, Pi.sub_apply, Pi.neg_apply, mul_sub, mul_neg, Finset.sum_sub_distrib,
      Finset.sum_neg_distrib, neg_mul] at h ⊢
    linarith
  refine ⟨x, p2 - p1, p4 - p3, -p6, ⟨hxX, hxY, hx0, hxu⟩, ⟨?_, ?_⟩, hval, ?_, ?_⟩
  · intro i
    have := hp (Sum.inr (Sum.inr i))
    simp only [Pi.neg_apply, Pi.zero_apply, p6] at this ⊢
    linarith
  · rw [hPz]
    intro j
    have := hp (Sum.inr (Sum.inl j))
    simp only [Pi.sub_apply, Pi.zero_apply, p5] at this ⊢
    linarith
  · intro x' h1 h2 h3 h4
    have := hopt x' ((hfeasA x').2 ⟨h1, h2, h3, h4⟩)
    simp only [neg_dotProduct] at this
    linarith
  · intro zX' zY' zu' hzu' hP'
    rw [← hval]
    exact sd_wd X Y bR uR c y x hxX hxY hx0 hxu zX' zY' zu' hzu' hP'
