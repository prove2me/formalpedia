-- Prove2me | solution 1 for TransducerLCU.reuseNormalizationAmplification
-- status  : ACCEPTED   (prove)
-- author  : @Yuxin
-- created : 2026-12-12T20:01:31.817117+00:00
-- url     : https://prove2.me/submissions/02a740f8-517a-49cf-b3f3-26b3f9c49fa4

import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

open Matrix
open scoped Matrix.Norms.L2Operator

theorem solution {ι : Type} [Fintype ι] [DecidableEq ι]
    (U P V : Matrix ι ι ℂ)
    (hU : U ∈ Matrix.unitaryGroup ι ℂ) (hP : Pᴴ = P) (hPP : P * P = P)
    (hV : V * Vᴴ * V = V) (hnV : ‖V‖ ≤ 1) (hnQ : ‖P * U * P‖ ≤ 1) :
    let Q := P * U * P
    let R := 1 - (2 : ℂ) • P
    (-(P * U * R * Uᴴ * R * U * P) = (3 : ℂ) • Q - (4 : ℂ) • (Q * Qᴴ * Q) ∧
      ‖-(P * U * R * Uᴴ * R * U * P) - V‖ ≤ 5 * ‖(2 : ℂ) • Q - V‖) := by
  dsimp only
  let Q : Matrix ι ι ℂ := P * U * P
  change _ = (3 : ℂ) • Q - (4 : ℂ) • (Q * Qᴴ * Q) ∧ _ ≤ 5 * ‖(2 : ℂ) • Q - V‖
  have hUl : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  have hUr : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hU
  have hQ : Qᴴ = P * Uᴴ * P := by
    dsimp [Q]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hP, mul_assoc]
  have hId : -(P * U * (1 - (2 : ℂ) • P) * Uᴴ * (1 - (2 : ℂ) • P) * U * P) =
      (3 : ℂ) • Q - (4 : ℂ) • (Q * Qᴴ * Q) := by
    rw [hQ]
    dsimp only [Q]
    have h₀ : P * U * (1 - (2 : ℂ) • P) * Uᴴ =
        P - (2 : ℂ) • (P * U * P * Uᴴ) := by
      rw [mul_sub, mul_one, Matrix.mul_smul, sub_mul, Matrix.smul_mul, mul_assoc P U Uᴴ,
        hUr, mul_one]
    rw [h₀]
    simp only [sub_mul, mul_sub, mul_one, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, hPP]
    have h₁ : P * U * P * Uᴴ * U * P = P * U * P := by
      rw [mul_assoc (P * U * P) Uᴴ U, hUl, mul_one, mul_assoc (P * U) P P, hPP]
    rw [h₁]
    have h₂ : (P * U * P) * (P * Uᴴ * P) * (P * U * P) = P * U * P * Uᴴ * P * U * P := by
      simp only [mul_assoc, ← mul_assoc P P, hPP]
    rw [h₂]
    module
  refine ⟨hId, ?_⟩
  rw [hId]
  let A : Matrix ι ι ℂ := (2 : ℂ) • Q
  let d : ℝ := ‖A - V‖
  have hA : ‖A‖ ≤ 2 := by
    dsimp only [A]
    rw [norm_smul, show ‖(2 : ℂ)‖ = 2 by norm_num]
    simpa using mul_le_mul_of_nonneg_left hnQ (show (0 : ℝ) ≤ 2 by norm_num)
  have hc : Aᴴ = (2 : ℂ) • Qᴴ := by
    simp [A, Matrix.conjTranspose_smul]
  have hpoly : (3 : ℂ) • Q - (4 : ℂ) • (Q * Qᴴ * Q) - V =
      (3 / 2 : ℂ) • (A - V) - (1 / 2 : ℂ) • (A * Aᴴ * A - V * Vᴴ * V) := by
    rw [hc, hV]
    simp only [A, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_sub]
    module
  have hd : 0 ≤ d := norm_nonneg _
  have hstar : ‖Aᴴ - Vᴴ‖ = d := by
    rw [← Matrix.conjTranspose_sub, Matrix.l2_opNorm_conjTranspose]
  have htelescope : A * Aᴴ * A - V * Vᴴ * V =
      (A - V) * Aᴴ * A + V * (Aᴴ - Vᴴ) * A + V * Vᴴ * (A - V) := by
    noncomm_ring
  have hfirst : ‖(A - V) * Aᴴ * A‖ ≤ 4 * d := by
    calc
      _ ≤ ‖A - V‖ * ‖Aᴴ‖ * ‖A‖ := by
        exact (norm_mul_le _ _).trans
          (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ d * 2 * 2 := by
        rw [Matrix.l2_opNorm_conjTranspose]
        exact mul_le_mul (mul_le_mul_of_nonneg_left hA hd) hA (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have hsecond : ‖V * (Aᴴ - Vᴴ) * A‖ ≤ 2 * d := by
    calc
      _ ≤ ‖V‖ * ‖Aᴴ - Vᴴ‖ * ‖A‖ := by
        exact (norm_mul_le _ _).trans
          (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ 1 * d * 2 := by
        rw [hstar]
        exact mul_le_mul (mul_le_mul_of_nonneg_right hnV hd) hA (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have hthird : ‖V * Vᴴ * (A - V)‖ ≤ d := by
    calc
      _ ≤ ‖V‖ * ‖Vᴴ‖ * ‖A - V‖ := by
        exact (norm_mul_le _ _).trans
          (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ 1 * 1 * d := by
        rw [Matrix.l2_opNorm_conjTranspose]
        exact mul_le_mul_of_nonneg_right (mul_le_mul hnV hnV (norm_nonneg _) zero_le_one) hd
      _ = _ := by ring
  have hcubic : ‖A * Aᴴ * A - V * Vᴴ * V‖ ≤ 7 * d := by
    rw [htelescope]
    refine (norm_add_le _ _).trans ?_
    have hsum := norm_add_le ((A - V) * Aᴴ * A) (V * (Aᴴ - Vᴴ) * A)
    linarith
  rw [hpoly]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, norm_smul, show ‖(3 / 2 : ℂ)‖ = 3 / 2 by norm_num [norm_div],
    show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num [norm_div]]
  linarith
