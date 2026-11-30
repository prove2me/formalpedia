-- Prove2me | solution 1 for SubdetDiameter.Gauss.stdGaussian_density
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T11:38:39.963309+00:00
-- url     : https://prove2.me/submissions/3e81a45d-807d-4d06-bb38-4ca0669303ec

import Mathlib
import Definitions.hex_58.hex_c5.Def_Hirsch_model
import Definitions.hex_89.hex_1a.Def_SubdetDiameter_Polytope_model
import Theorems.hex_6a.hex_51.Thm_BosonicResources_multivariateGaussian_density
open scoped RealInnerProductSpace Matrix
open MeasureTheory ProbabilityTheory
theorem solution (n : ℕ) :
    stdGaussian (EuclideanSpace ℝ (Fin n)) =
      (volume : Measure (EuclideanSpace ℝ (Fin n))).withDensity (fun x =>
        ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ ^ n * Real.exp (-‖x‖ ^ 2 / 2))) := by
  rw [← multivariateGaussian_zero_one,
    BosonicResources.multivariateGaussian_density 0 (1 : Matrix (Fin n) (Fin n) ℝ)
      Matrix.PosDef.one]
  congr 1
  funext x
  congr 1
  have hsq : (2 * Real.pi) ^ n = (Real.sqrt (2 * Real.pi) ^ n) ^ 2 := by
    rw [← pow_mul, mul_comm n 2, pow_mul, Real.sq_sqrt (by positivity)]
  have h1 : (1 : ℝ) / Real.sqrt ((2 * Real.pi) ^ Fintype.card (Fin n) *
      (1 : Matrix (Fin n) (Fin n) ℝ).det) = (Real.sqrt (2 * Real.pi))⁻¹ ^ n := by
    rw [Matrix.det_one, mul_one, Fintype.card_fin, hsq, Real.sqrt_sq (by positivity),
      one_div, inv_pow]
  have h2 : (WithLp.ofLp x - WithLp.ofLp (0 : EuclideanSpace ℝ (Fin n))) ⬝ᵥ
      ((1 : Matrix (Fin n) (Fin n) ℝ)⁻¹ *ᵥ (WithLp.ofLp x - WithLp.ofLp (0 : EuclideanSpace ℝ (Fin n))))
      = ‖x‖ ^ 2 := by
    rw [inv_one, Matrix.one_mulVec]
    simp only [WithLp.ofLp_zero, sub_zero]
    rw [EuclideanSpace.real_norm_sq_eq, dotProduct]
    simp [pow_two]
  rw [h1, h2]
  ring_nf
