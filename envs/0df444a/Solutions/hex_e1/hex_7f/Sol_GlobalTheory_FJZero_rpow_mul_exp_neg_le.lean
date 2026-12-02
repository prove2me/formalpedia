-- Prove2me | solution 1 for GlobalTheory.FJZero.rpow_mul_exp_neg_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T11:00:09.962802+00:00
-- url     : https://prove2.me/submissions/177e08d4-fad6-4802-ab9d-f9b6dc83fe1c

import Mathlib
import Definitions.hex_0c.hex_b2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_CuspidalExponentialDecay
import Definitions.hex_47.hex_a4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_ModerateCoefficientPositivityHolds
import Definitions.hex_d8.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_M3bExpHolds
import Definitions.hex_0e.hex_93.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_CuspidalDecayHolds
import Definitions.hex_56.hex_c3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_RealFlowPeriodsSpanEqTop
import Definitions.hex_ad.hex_69.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_PeriodLatticeCountable
import Definitions.hex_a7.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_FirstMinimumInvariantContinuousPosOnFrames
import Definitions.hex_d2.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_MahlerCompactness
import Definitions.hex_ca.hex_25.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_FirstMinimumEqZeroOfRankZero
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Complex MeasureTheory Filter Topology ReciprocityTheory.ChartRestriction.G.FD
open scoped Pointwise
open GlobalTheory GlobalTheory.FJZero
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
namespace GlobalTheory.FJZero
theorem _root_.solution (a b : ℝ) (ha : 0 ≤ a) (hb : 0 < b) :
    ∃ M : ℝ, ∀ u : ℝ, 0 ≤ u → u ^ a * Real.exp (-b * u) ≤ M := by
  refine ⟨((a + 1) / b) ^ a, fun u hu => ?_⟩
  have h1 : u ≤ (a + 1) / b * Real.exp (b * u / (a + 1)) := by
    have h := Real.add_one_le_exp (b * u / (a + 1))
    calc u = (a + 1) / b * (b * u / (a + 1)) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h2 : u ^ a ≤ ((a + 1) / b) ^ a * Real.exp (b * u / (a + 1) * a) := by
    rw [Real.exp_mul, ← Real.mul_rpow (by positivity) (Real.exp_pos _).le]
    exact Real.rpow_le_rpow hu h1 ha
  have h3 : Real.exp (b * u / (a + 1) * a) * Real.exp (-b * u) ≤ 1 := by
    rw [← Real.exp_add, Real.exp_le_one_iff]
    have : b * u / (a + 1) * a ≤ b * u := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith [mul_nonneg hb.le hu]
    linarith
  calc u ^ a * Real.exp (-b * u)
      ≤ ((a + 1) / b) ^ a * Real.exp (b * u / (a + 1) * a) * Real.exp (-b * u) :=
        mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
    _ = ((a + 1) / b) ^ a * (Real.exp (b * u / (a + 1) * a) * Real.exp (-b * u)) := by ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) h3
end GlobalTheory.FJZero
