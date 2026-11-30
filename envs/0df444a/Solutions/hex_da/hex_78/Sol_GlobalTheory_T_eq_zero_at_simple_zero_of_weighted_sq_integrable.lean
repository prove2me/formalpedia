-- Prove2me | solution 1 for GlobalTheory.T.eq_zero_at_simple_zero_of_weighted_sq_integrable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T07:27:45.13774+00:00
-- url     : https://prove2.me/submissions/b3ef9bcb-f275-4c0e-8eb7-a2060ac76fbe

import Mathlib
import Definitions.hex_57.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VanishAtSimpleZeroOfWeightedSqIntegrable
import Definitions.hex_af.hex_7f.Def_ReciprocityTheory_L2DbarEstimates_Imports
import Definitions.hex_66.hex_b8.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_FourSignHolds
import Definitions.hex_b7.hex_e2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__L2ExtensionLogCanonical_fb563d4d44e4f50d
import Definitions.hex_98.hex_f5.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EtaleEmpty
import Definitions.hex_62.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VanishAtSimpleZeroOfWeightedSqIntegrableStatement
import Theorems.hex_89.hex_93.Thm_GlobalTheory_vanish_at_simple_zero_of_weighted_sq_integrable
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology Metric ReciprocityTheory.L2DbarEstimates ReciprocityTheory.L2DbarEstimates.Y GlobalTheory.OTY GlobalTheory.Published.L2Extension
open scoped ENNReal ContDiff
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (n : ℕ), 1 ≤ n → ∀ (p : V n) (O : Set (V n)) (Z : V n → V n) (lam : V n → ℝ), IsOpen O → p ∈ O → DifferentiableOn ℂ Z O → Z p = 0 → (fderiv ℂ Z p).det ≠ 0 → ContinuousOn lam O → ∀ u : V n → ℂ, ContinuousOn u O → ∫⁻ v in O, ENNReal.ofReal (‖u v‖ ^ 2 * Real.exp (-((n : ℝ) * Real.log (‖Z v‖ ^ 2 * Real.exp (-lam v))))) < ⊤ → u p = 0 := by
  first | exact @GlobalTheory.vanish_at_simple_zero_of_weighted_sq_integrable | exact GlobalTheory.vanish_at_simple_zero_of_weighted_sq_integrable | (intros; apply GlobalTheory.vanish_at_simple_zero_of_weighted_sq_integrable <;> assumption)
end _root_.GlobalTheory.T
