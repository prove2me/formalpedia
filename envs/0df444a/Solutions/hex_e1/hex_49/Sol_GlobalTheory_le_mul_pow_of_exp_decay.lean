-- Prove2me | solution 1 for GlobalTheory.le_mul_pow_of_exp_decay
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T18:13:07.436516+00:00
-- url     : https://prove2.me/submissions/a8e2af56-b271-45d7-9d7e-435514bfb5be

import Mathlib
import Definitions.hex_82.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_WeightFunctionOnFrames
import Definitions.hex_0c.hex_b2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_CuspidalExponentialDecay
import Definitions.hex_0e.hex_93.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_CuspidalDecayHolds
import Definitions.hex_bd.hex_da.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_MinimumGrowthBounds
import Definitions.hex_9c.hex_41.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_LeMulPowOfExpDecay

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates MeasureTheory Topology
open scoped ContDiff ENNReal Matrix
open GlobalTheory
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace GlobalTheory
theorem _root_.solution {c c₁ l φ K K' nF s : ℝ} (T : ℕ) (hc : 0 ≤ c₁) (hl : 0 ≤ l)
    (hnF : nF ≤ K * Real.exp (-2 * Real.pi * c₁ / l)) (hK' : Real.exp (-(2 * c * φ)) ≤ K' * s)
    (hp : (T : ℝ) * c * φ ≤ c₁ / l) : nF ≤ max K 0 * K' ^ T * s ^ T := by
  have hq : 0 ≤ c₁ / l := div_nonneg hc hl
  have h1 : Real.exp (-2 * Real.pi * c₁ / l) ≤ Real.exp (-(2 * c * φ)) ^ T := by
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have e : -2 * Real.pi * c₁ / l = -2 * Real.pi * (c₁ / l) := by ring
    rw [e]
    nlinarith [Real.pi_gt_three]
  have h2 : Real.exp (-(2 * c * φ)) ^ T ≤ (K' * s) ^ T :=
    pow_le_pow_left₀ (Real.exp_pos _).le hK' T
  calc nF ≤ K * Real.exp (-2 * Real.pi * c₁ / l) := hnF
    _ ≤ max K 0 * Real.exp (-2 * Real.pi * c₁ / l) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
    _ ≤ max K 0 * (K' * s) ^ T := mul_le_mul_of_nonneg_left (h1.trans h2) (le_max_right _ _)
    _ = max K 0 * K' ^ T * s ^ T := by rw [mul_pow, mul_assoc]
end GlobalTheory
