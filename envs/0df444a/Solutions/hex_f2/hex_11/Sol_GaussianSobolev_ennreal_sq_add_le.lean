-- Prove2me | solution 1 for GaussianSobolev.ennreal_sq_add_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:19:12.100064+00:00
-- url     : https://prove2.me/submissions/96181b4f-aa3b-479b-817b-43d132ebe530

import Definitions.hex_0c.hex_b9.Def_SLT_GaussianSobolevDense_Defs
import Definitions.hex_b4.hex_a1.Def_SLT_GaussianSobolevDense_Cutoff
import Definitions.hex_76.hex_d0.Def_SLT_GaussianSobolevDense_Mollification
import Definitions.hex_ba.hex_ab.Def_SLT_GaussianSobolevDense_Density

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology GaussianMeasure
open scoped ENNReal NNReal Topology
open GaussianSobolev
variable {n : ℕ}
namespace GaussianSobolev
theorem _root_.solution (a b : ℝ≥0∞) : (a + b)^2 ≤ 2 * a^2 + 2 * b^2 := by
  by_cases ha : a = ⊤
  · simp [ha]
  by_cases hb : b = ⊤
  · simp [hb]
  -- Both finite case: lift to NNReal
  lift a to ℝ≥0 using ha
  lift b to ℝ≥0 using hb
  simp only [← ENNReal.coe_add, ← ENNReal.coe_pow, ← ENNReal.coe_mul, ← ENNReal.coe_ofNat]
  rw [ENNReal.coe_le_coe]
  -- NNReal arithmetic: (a + b)² ≤ 2(a² + b²) = 2a² + 2b² by AM-GM
  calc (a + b)^2 ≤ 2 * (a^2 + b^2) := add_sq_le
    _ = 2 * a^2 + 2 * b^2 := by ring
end GaussianSobolev
