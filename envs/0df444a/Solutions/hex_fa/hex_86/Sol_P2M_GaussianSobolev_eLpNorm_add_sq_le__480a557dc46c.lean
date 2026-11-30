-- Prove2me | solution 1 for P2M_GaussianSobolev_eLpNorm_add_sq_le__480a557dc46c
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:34:49.963133+00:00
-- url     : https://prove2.me/submissions/8944715f-f323-4af8-8c32-c532cff620d5

import Definitions.hex_0c.hex_b9.Def_SLT_GaussianSobolevDense_Defs
import Definitions.hex_b4.hex_a1.Def_SLT_GaussianSobolevDense_Cutoff
import Definitions.hex_76.hex_d0.Def_SLT_GaussianSobolevDense_Mollification
import Definitions.hex_ba.hex_ab.Def_SLT_GaussianSobolevDense_Density
import Theorems.hex_f2.hex_11.Thm_GaussianSobolev_ennreal_sq_add_le

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology GaussianMeasure
open scoped ENNReal NNReal Topology
open GaussianSobolev
variable {n : ℕ}
namespace GaussianSobolev
theorem _root_.solution (f g : E n → ℝ) (μ : Measure (E n))
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ) :
    eLpNorm (f + g) 2 μ ^ 2 ≤ 2 * eLpNorm f 2 μ ^ 2 + 2 * eLpNorm g 2 μ ^ 2 := by
  have h2 : (1 : ℝ≥0∞) ≤ 2 := by norm_num
  have htri := eLpNorm_add_le hf hg h2
  calc eLpNorm (f + g) 2 μ ^ 2
      ≤ (eLpNorm f 2 μ + eLpNorm g 2 μ)^2 := ENNReal.pow_le_pow_left htri
    _ ≤ 2 * eLpNorm f 2 μ ^ 2 + 2 * eLpNorm g 2 μ ^ 2 := ennreal_sq_add_le _ _
end GaussianSobolev
