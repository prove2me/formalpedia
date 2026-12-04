-- Prove2me | solution 1 for Formalism.CohomologicalDescent.LargeParameterEstimates.eventually_power_le_exp_mul_power
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T06:43:34.391837+00:00
-- url     : https://prove2.me/submissions/eb4d4c4a-2114-4e6e-a553-c7b8fda677f5

import Definitions.hex_e1.hex_fc.Def_Formalism_PieriBlockIdeals_TailInequalityEventually
import Definitions.hex_c7.hex_c2.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_ParameterBounds
import Definitions.hex_21.hex_bb.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_CorollaryOfParamsSevenLinkage
import Definitions.hex_0f.hex_ad.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_LargeParameterEstimates
import Theorems.hex_35.hex_55.Thm_Formalism_CohomologicalDescent_LargeParameterEstimates_eventually_power_le_exp_power

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.LargeParameterEstimates
open Classical
open Formalism.CohomologicalDescent.LogSmallConstantBounds
namespace Formalism.CohomologicalDescent.LargeParameterEstimates
theorem _root_.solution (c a β δ : ℝ) (hβ : 0 < β) (hδ : 0 < δ) :
    ∀ᶠ x : ℝ in Filter.atTop, c * x ^ a ≤ Real.exp (β * x ^ δ) := by
  have hδ2 : 0 < δ / 2 := by positivity
  have e1 := eventually_power_le_exp_power c a (δ / 2) hδ2
  have e2 := (tendsto_rpow_atTop hδ2).eventually_ge_atTop (1 / β)
  filter_upwards [e1, e2, Filter.eventually_gt_atTop (0 : ℝ)] with x h1 h2 hx0
  have h2' : 1 / β ≤ x ^ (δ / 2) := h2
  have hy : 0 < x ^ (δ / 2) := by positivity
  have hsplit : x ^ δ = x ^ (δ / 2) * x ^ (δ / 2) := by
    rw [← Real.rpow_add hx0]; congr 1; ring
  have h3 : 1 ≤ β * x ^ (δ / 2) := by
    have := mul_le_mul_of_nonneg_left h2' hβ.le
    rwa [mul_one_div_cancel hβ.ne'] at this
  have h4 : x ^ (δ / 2) ≤ β * x ^ δ := by
    rw [hsplit]; nlinarith [mul_le_mul_of_nonneg_left h3 hy.le]
  exact h1.trans (Real.exp_le_exp.2 h4)
end Formalism.CohomologicalDescent.LargeParameterEstimates
