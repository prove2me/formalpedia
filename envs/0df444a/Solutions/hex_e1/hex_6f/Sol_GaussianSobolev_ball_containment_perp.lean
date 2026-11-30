-- Prove2me | solution 1 for GaussianSobolev.ball_containment_perp
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:33:06.572181+00:00
-- url     : https://prove2.me/submissions/5bcb1fa1-5cbe-4ff0-b829-cc41137d3264

import Definitions.hex_0c.hex_b9.Def_SLT_GaussianSobolevDense_Defs
import Definitions.hex_b4.hex_a1.Def_SLT_GaussianSobolevDense_Cutoff

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology GaussianMeasure
open scoped ENNReal NNReal Topology
open GaussianSobolev
variable {n : ℕ}
namespace GaussianSobolev
theorem _root_.solution {R t : ℝ} {x w : E n}
    (hR : 0 < R) (hnorm_eq : ‖x‖ = R) (hw : @inner ℝ (E n) _ x w = 0)
    (ht_pos : 0 < t) (ht_le : t ≤ 1/2)
    (ht_bound : t ≤ R^2 / (R^2 + ‖w‖^2 + 1)) :
    ‖(1 - t) • x + t • w‖ < R := by
  have h1 : ‖(1 - t) • x + t • w‖^2 = (1 - t)^2 * R^2 + t^2 * ‖w‖^2 := by
    rw [norm_add_pow_two_real]
    simp only [norm_smul, Real.norm_of_nonneg (by linarith : 0 ≤ 1 - t),
      Real.norm_of_nonneg ht_pos.le, inner_smul_left, inner_smul_right, hw,
      mul_zero, hnorm_eq, add_zero]
    ring
  have h2 : (1 - t)^2 * R^2 + t^2 * ‖w‖^2 < R^2 := by
    have hdenom_pos : 0 < R^2 + ‖w‖^2 + 1 := by linarith [sq_nonneg R, sq_nonneg ‖w‖]
    have hkey : t * (R^2 + ‖w‖^2) < R^2 := by
      have h1' : t * (R^2 + ‖w‖^2 + 1) ≤ R^2 := by
        have ht_ineq_eq : (R^2 / (R^2 + ‖w‖^2 + 1)) * (R^2 + ‖w‖^2 + 1) = R^2 := by field_simp
        calc t * (R^2 + ‖w‖^2 + 1) ≤ (R^2 / (R^2 + ‖w‖^2 + 1)) * (R^2 + ‖w‖^2 + 1) :=
            mul_le_mul_of_nonneg_right ht_bound hdenom_pos.le
          _ = R^2 := ht_ineq_eq
      linarith [mul_pos ht_pos (by linarith : (0:ℝ) < 1)]
    nlinarith [sq_nonneg (1 - t), sq_nonneg ‖w‖, sq_nonneg R, sq_nonneg t]
  have hnorm_nonneg : 0 ≤ ‖(1 - t) • x + t • w‖ := norm_nonneg _
  have hsq_lt : ‖(1 - t) • x + t • w‖^2 < R^2 := by linarith [h1, h2]
  exact (sq_lt_sq₀ hnorm_nonneg (le_of_lt hR)).mp hsq_lt
end GaussianSobolev
