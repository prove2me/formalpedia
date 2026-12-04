-- Prove2me | solution 1 for QubitPhaseEst.eq_8
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T16:41:50.645613+00:00
-- url     : https://prove2.me/submissions/8e859445-c967-4e95-bb4b-74ddcc257d00

import Mathlib
import Definitions.hex_76.hex_23.Def_QubitPhaseEst_blochState
import Definitions.hex_3c.hex_7c.Def_QubitPhaseEst_infidCost

open scoped Matrix ComplexOrder MatrixOrder

namespace QubitPhaseEstEq8

lemma trace_sq_fin_two (S : Matrix (Fin 2) (Fin 2) ℂ) :
    S.trace ^ 2 = (S * S).trace + 2 * S.det := by
  simp [Matrix.trace_fin_two, Matrix.det_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  ring

lemma ofReal_of_nonneg {z : ℂ} (hz : 0 ≤ z) : z = (z.re : ℂ) := by
  apply Complex.ext <;> simp [(Complex.nonneg_iff.mp hz).2.symm]

lemma re_nonneg_of_nonneg {z : ℂ} (hz : 0 ≤ z) : 0 ≤ z.re := (Complex.nonneg_iff.mp hz).1

/-- Squared root fidelity of two positive semidefinite qubit matrices. -/
lemma rootFidelity_sq (A B : Matrix (Fin 2) (Fin 2) ℂ) (hA : A.PosSemidef) (hB : B.PosSemidef) :
    QAlgorithms.rootFidelity A B ^ 2 =
      (A * B).trace.re + 2 * Real.sqrt (A.det.re * B.det.re) := by
  have hsA : cfc Real.sqrt A = CFC.sqrt A := by rw [CFC.sqrt_eq_real_sqrt A hA.nonneg, cfcₙ_eq_cfc]
  set s := CFC.sqrt A with hs_def
  have hs0 : s.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)
  have hss : s * s = A := CFC.sqrt_mul_sqrt_self A hA.nonneg
  set M := s * B * s with hM_def
  have hM : M.PosSemidef := by
    simpa [hs0.1.eq] using hB.mul_mul_conjTranspose_same s
  have hsM : cfc Real.sqrt M = CFC.sqrt M := by rw [CFC.sqrt_eq_real_sqrt M hM.nonneg, cfcₙ_eq_cfc]
  set S := CFC.sqrt M with hS_def
  have hS0 : S.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg M)
  have hSS : S * S = M := CFC.sqrt_mul_sqrt_self M hM.nonneg
  have htr : M.trace = (A * B).trace := by
    rw [hM_def, Matrix.trace_mul_cycle, ← hss, Matrix.mul_assoc]
  have hdet : M.det = A.det * B.det := by
    rw [hM_def, Matrix.det_mul, Matrix.det_mul, ← hss, Matrix.det_mul]; ring
  have hT := trace_sq_fin_two S
  rw [hSS, htr] at hT
  have hDS : S.det ^ 2 = A.det * B.det := by
    rw [sq, ← Matrix.det_mul, hSS, hdet]
  have ht := ofReal_of_nonneg hS0.trace_nonneg
  have hd := ofReal_of_nonneg hS0.det_nonneg
  have ha := ofReal_of_nonneg hA.det_nonneg
  have hb := ofReal_of_nonneg hB.det_nonneg
  have hd0 := re_nonneg_of_nonneg hS0.det_nonneg
  unfold QAlgorithms.rootFidelity
  rw [hsA, hsM]
  rw [ha, hb, hd] at hDS
  have hDS' : S.det.re ^ 2 = A.det.re * B.det.re := by exact_mod_cast hDS
  have hsq : Real.sqrt (A.det.re * B.det.re) = S.det.re := by
    rw [← hDS', Real.sqrt_sq hd0]
  rw [hsq]
  have := congrArg Complex.re hT
  rw [ht, hd] at this
  simpa [sq, Complex.mul_re] using this

open QubitPhaseEst in
lemma blochState_psd (n : Fin 3 → ℝ) (hn : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 < 1) :
    (blochState n).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [blochState, BBPSSW.Distill.pauli, Matrix.conjTranspose_apply] <;> ring
  · rw [Complex.nonneg_iff]
    simp [blochState, BBPSSW.Distill.pauli, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    have hz : 0 < 1 + n 2 := by nlinarith [sq_nonneg (n 0), sq_nonneg (n 1), sq_nonneg (n 2 + 1)]
    have hr : 0 ≤ 1 - n 0 ^ 2 - n 1 ^ 2 - n 2 ^ 2 := by linarith
    constructor
    · nlinarith [sq_nonneg ((1 + n 2) * (x 0).re + n 0 * (x 1).re + n 1 * (x 1).im),
        sq_nonneg ((1 + n 2) * (x 0).im + n 0 * (x 1).im - n 1 * (x 1).re),
        mul_nonneg hr (add_nonneg (sq_nonneg (x 1).re) (sq_nonneg (x 1).im))]
    · ring

open QubitPhaseEst in
lemma shift_eq (φ : ℝ) : oneQubitShift φ =
    Matrix.diagonal ![(Real.cos (φ / 2) : ℂ) - (Real.sin (φ / 2) : ℂ) * Complex.I,
      (Real.cos (φ / 2) : ℂ) + (Real.sin (φ / 2) : ℂ) * Complex.I] := by
  unfold oneQubitShift
  congr 1
  ext i
  fin_cases i <;> simp [Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin, sub_eq_add_neg]
  rw [← neg_mul, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg, neg_mul]

end QubitPhaseEstEq8

open QubitPhaseEst QubitPhaseEstEq8 in
theorem solution (n : Fin 3 → ℝ) (hn : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 < 1) (φ : ℝ) :
    infidCost (blochState n) φ = (n 0 ^ 2 + n 1 ^ 2) / 2 * (1 - Real.cos φ) := by
  have hρ := blochState_psd n hn
  have hA := hρ.mul_mul_conjTranspose_same (oneQubitShift φ)
  unfold infidCost
  rw [rootFidelity_sq _ _ hA hρ, shift_eq]
  have hc : Real.cos φ = 1 - 2 * Real.sin (φ / 2) ^ 2 := by
    have := Real.cos_two_mul (φ / 2); rw [show 2 * (φ / 2) = φ by ring] at this; nlinarith [Real.sin_sq_add_cos_sq (φ / 2)]
  have h1 := Real.sin_sq_add_cos_sq (φ / 2)
  rw [hc]
  generalize Real.cos (φ / 2) = c at h1 ⊢
  generalize Real.sin (φ / 2) = s at h1 ⊢
  have hdet : ∀ M : Matrix (Fin 2) (Fin 2) ℂ, M.det.re = (M 0 0 * M 1 1 - M 0 1 * M 1 0).re :=
    fun M => by rw [Matrix.det_fin_two]
  rw [hdet, hdet]
  simp [blochState, BBPSSW.Distill.pauli, Matrix.trace_fin_two,
    Matrix.mul_apply, Fin.sum_univ_two]
  set D := (1 - n 0 ^ 2 - n 1 ^ 2 - n 2 ^ 2) / 4 with hD
  have hD0 : 0 ≤ D := by rw [hD]; linarith
  have hsq : ∀ X : ℝ, X = D ^ 2 → √X = D := fun X hX => by rw [hX, Real.sqrt_sq hD0]
  rw [hsq]
  · rw [hD]
    linear_combination (-(n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 + 1) / 2) * h1
  · rw [hD]
    linear_combination ((1 - n 0 ^ 2 - n 1 ^ 2 - n 2 ^ 2) / 4) ^ 2 * (c ^ 2 + s ^ 2 + 1) * h1
