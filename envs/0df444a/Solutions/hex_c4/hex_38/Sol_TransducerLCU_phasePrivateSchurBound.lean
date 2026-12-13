-- Prove2me | solution 1 for TransducerLCU.phasePrivateSchurBound
-- status  : ACCEPTED   (prove)
-- author  : @Yuxin
-- created : 2026-12-13T14:37:49.356113+00:00
-- url     : https://prove2.me/submissions/5d1da510-e27a-41a7-a836-cffee45f9aba

import Mathlib

open Matrix

noncomputable section
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

private theorem schurNormOne {A : Type} [Fintype A] [DecidableEq A] :
    ‖(1 : Matrix A A ℂ)‖ ≤ 1 := by
  have hh := Matrix.l2_opNorm_conjTranspose_mul_self (1 : Matrix A A ℂ)
  simp only [Matrix.conjTranspose_one, one_mul] at hh
  nlinarith [sq_nonneg (‖(1 : Matrix A A ℂ)‖ - 1)]

private theorem schurGramBound {A B : Type} [Fintype A] [DecidableEq A] [Fintype B]
    (M : Matrix B A ℂ) (b : ℝ) (hb : 0 ≤ b) (h : ‖Mᴴ * M‖ ≤ b ^ 2) :
    ‖M‖ ≤ b := by
  rw [Matrix.l2_opNorm_conjTranspose_mul_self] at h
  nlinarith [norm_nonneg M]

private theorem schurStackBound {A B : Type} [Fintype A] [DecidableEq A] [Fintype B]
    (V : Matrix A A ℂ) (W : Matrix B A ℂ) :
    ‖Matrix.fromRows V W‖ ≤ ‖V‖ + ‖W‖ := by
  apply schurGramBound _ _ (by positivity)
  rw [Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose, Matrix.fromCols_mul_fromRows]
  calc
    _ ≤ ‖Vᴴ * V‖ + ‖Wᴴ * W‖ := norm_add_le _ _
    _ ≤ _ := by
      rw [Matrix.l2_opNorm_conjTranspose_mul_self, Matrix.l2_opNorm_conjTranspose_mul_self]
      nlinarith [mul_nonneg (norm_nonneg V) (norm_nonneg W)]

private theorem schurHermitianInverse {A : Type} [Fintype A] [DecidableEq A]
    (Z : Matrix A A ℂ) (hZ : Z.IsHermitian) :
    IsUnit (1 - Complex.I • Z) ∧ ‖(1 - Complex.I • Z)⁻¹‖ ≤ 1 := by
  let L : Matrix A A ℂ := 1 - Complex.I • Z
  let U := L⁻¹
  have hadj : Lᴴ = 1 + Complex.I • Z := by
    simp [L, Matrix.conjTranspose_smul, hZ.eq, sub_eq_add_neg, neg_smul]
  have hGram : Lᴴ * L = 1 + Zᴴ * Z := by
    rw [hadj, hZ.eq]
    dsimp [L]
    simp only [add_mul, mul_sub, mul_one, one_mul, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, Complex.I_mul_I, neg_one_smul]
    abel
  have hUnit : IsUnit L := by
    have hu : IsUnit (Lᴴ * L) := by
      rw [hGram]
      exact (Matrix.PosDef.one.add_posSemidef (Matrix.posSemidef_conjTranspose_mul_self Z)).isUnit
    exact isUnit_of_mul_isUnit_right hu
  have hLU : L * U = 1 := Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det L).mp hUnit)
  have heq : Uᴴ * U + (Z * U)ᴴ * (Z * U) = 1 := by
    calc
      _ = Uᴴ * (Lᴴ * L) * U := by
        simp only [hGram, Matrix.conjTranspose_mul, Matrix.mul_assoc,
          Matrix.mul_add, add_mul, one_mul]
      _ = _ := by
        rw [← Matrix.mul_assoc Uᴴ, ← Matrix.conjTranspose_mul, Matrix.mul_assoc,
          hLU, Matrix.conjTranspose_one, one_mul]
  have hPos : 0 ≤ Uᴴ * U := Matrix.nonneg_iff_posSemidef.mpr
    (Matrix.posSemidef_conjTranspose_mul_self U)
  have hPos' : 0 ≤ (Z * U)ᴴ * (Z * U) := Matrix.nonneg_iff_posSemidef.mpr
    (Matrix.posSemidef_conjTranspose_mul_self (Z * U))
  have hLe : Uᴴ * U ≤ 1 := by
    rw [← heq]
    exact le_add_of_nonneg_right hPos'
  refine ⟨hUnit, schurGramBound U 1 (by norm_num) ?_⟩
  simpa using (CStarAlgebra.norm_le_norm_of_nonneg_of_le hPos hLe).trans schurNormOne

set_option maxHeartbeats 850000 in
theorem solution
    {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (H : Matrix A A ℂ) (E : Matrix A B ℂ) (F : Matrix B A ℂ) (T : Matrix B B ℂ)
    (c : ℝ) (hc : 1 ≤ c) (hT : IsUnit (1 - T))
    (hR : ‖(1 - T)⁻¹‖ ≤ c) (hE : ‖E * (1 - T)⁻¹‖ ≤ Real.sqrt c)
    (hF : ‖(1 - T)⁻¹ * F‖ ≤ Real.sqrt c)
    (hH : (H + E * (1 - T)⁻¹ * F).IsHermitian) :
    let T' := Matrix.fromBlocks (Complex.I • H) (Complex.I • E) F T
    IsUnit (1 - T') ∧ ‖(1 - T')⁻¹‖ ≤ 6 * c := by
  dsimp only
  let R := (1 - T)⁻¹
  let Z := H + E * R * F
  let L : Matrix A A ℂ := 1 - Complex.I • Z
  let U := L⁻¹
  obtain ⟨hL, hU⟩ := schurHermitianInverse Z hH
  have hLU : L * U = 1 := Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det L).mp hL)
  have hTR : (1 - T) * R = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det (1 - T)).mp hT)
  let N := (1 : Matrix (A ⊕ B) (A ⊕ B) ℂ) - Matrix.fromBlocks (Complex.I • H) (Complex.I • E) F T
  have hN : N = Matrix.fromBlocks (1 - Complex.I • H) (-(Complex.I • E)) (-F) (1 - T) := by
    ext (a | b) (a' | b') <;> simp [N, Matrix.one_apply, Matrix.sub_apply]
  let X : Matrix (A ⊕ B) A ℂ := Matrix.fromRows 1 (R * F)
  let Y : Matrix A (A ⊕ B) ℂ := Matrix.fromCols 1 (Complex.I • (E * R))
  let J : Matrix (A ⊕ B) B ℂ := Matrix.fromRows 0 1
  let D : Matrix (A ⊕ B) (A ⊕ B) ℂ := Matrix.fromBlocks 0 0 0 R
  let M := D + X * U * Y
  have hNX : N * X = Matrix.fromRows L 0 := by
    rw [hN]
    dsimp only [X]
    rw [Matrix.fromBlocks_mul_fromRows]
    simp only [Matrix.mul_one, Matrix.neg_mul, Matrix.smul_mul, ← Matrix.mul_assoc E,
      ← Matrix.mul_assoc (1 - T), hTR, Matrix.one_mul, neg_add_cancel]
    simp only [L, Z, smul_add, sub_eq_add_neg, neg_add_rev, add_assoc, add_comm, add_left_comm]
  have hND : N * D = Matrix.fromBlocks 0 (-(Complex.I • (E * R))) 0 1 := by
    rw [hN]
    simp [D, Matrix.fromBlocks_multiply, Matrix.neg_mul, Matrix.smul_mul, hTR]
  have hNM : N * M = 1 := by
    dsimp only [M]
    rw [mul_add, ← Matrix.mul_assoc N, ← Matrix.mul_assoc N, hNX, hND,
      Matrix.fromRows_mul, hLU, Matrix.zero_mul, Matrix.fromRows_mul_fromCols]
    simp only [Matrix.one_mul, Matrix.zero_mul]
    rw [Matrix.fromBlocks_add]
    simp [Matrix.fromBlocks_one]
  have hInv : N⁻¹ = M := Matrix.inv_eq_right_inv hNM
  have hD : ‖D‖ ≤ c := by
    have hJ : ‖J‖ ≤ 1 := by
      apply schurGramBound J 1 (by norm_num)
      simp only [J, Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose,
        Matrix.fromCols_mul_fromRows, Matrix.conjTranspose_zero, Matrix.conjTranspose_one,
        Matrix.zero_mul, Matrix.one_mul, zero_add, one_pow]
      exact schurNormOne
    have hDJ : D = J * R * Jᴴ := by
      rw [show J = Matrix.fromRows 0 1 by rfl, Matrix.fromRows_mul,
        Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose]
      simp only [Matrix.zero_mul, Matrix.one_mul, Matrix.conjTranspose_zero,
        Matrix.conjTranspose_one, Matrix.mul_fromCols, Matrix.mul_zero, Matrix.mul_one]
      ext (a | b) (a' | b') <;> rfl
    rw [hDJ]
    calc
      _ ≤ ‖J * R‖ * ‖Jᴴ‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ (1 * c) * 1 := by
        rw [Matrix.l2_opNorm_conjTranspose]
        exact mul_le_mul ((Matrix.l2_opNorm_mul _ _).trans
          (mul_le_mul hJ hR (norm_nonneg _) zero_le_one)) hJ (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have hX : ‖X‖ ≤ 1 + Real.sqrt c :=
    (schurStackBound _ _).trans (add_le_add schurNormOne hF)
  have hY : ‖Y‖ ≤ 1 + Real.sqrt c := by
    rw [← Matrix.l2_opNorm_conjTranspose Y]
    simp only [Y, Matrix.conjTranspose_fromCols_eq_fromRows_conjTranspose, Matrix.conjTranspose_one]
    apply (schurStackBound _ _).trans
    apply add_le_add schurNormOne
    rw [Matrix.l2_opNorm_conjTranspose, norm_smul, Complex.norm_I, one_mul]
    exact hE
  have hc0 : 0 ≤ c := by linarith
  have hs : 1 ≤ Real.sqrt c := by
    simpa using Real.sqrt_le_sqrt hc
  change IsUnit N ∧ ‖N⁻¹‖ ≤ 6 * c
  refine ⟨(Matrix.isUnit_iff_isUnit_det N).mpr (Matrix.isUnit_det_of_right_inverse hNM), ?_⟩
  rw [hInv]
  calc
    _ ≤ ‖D‖ + ‖X * U * Y‖ := norm_add_le _ _
    _ ≤ c + (1 + Real.sqrt c) * 1 * (1 + Real.sqrt c) := by
      refine add_le_add hD ((Matrix.l2_opNorm_mul _ _).trans ?_)
      exact mul_le_mul ((Matrix.l2_opNorm_mul _ _).trans
        (mul_le_mul hX hU (norm_nonneg _) (by positivity))) hY (norm_nonneg _) (by positivity)
    _ ≤ 6 * c := by
      nlinarith [Real.sq_sqrt hc0, mul_nonneg (sub_nonneg.mpr hs) (Real.sqrt_nonneg c)]
