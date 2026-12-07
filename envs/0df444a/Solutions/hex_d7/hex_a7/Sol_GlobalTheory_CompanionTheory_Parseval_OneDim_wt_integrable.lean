-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Parseval.OneDim.wt_integrable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T16:28:13.378958+00:00
-- url     : https://prove2.me/submissions/8c9e4dff-27fa-4f57-950a-1c8abb0af575

import Mathlib
import Definitions.hex_f7.hex_2f.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealGammaLimits_UnipotentTateFunctionalEquation
import Definitions.hex_d3.hex_48.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealGammaLimits_FunctionalEquationGL2GL1Complex
import Definitions.hex_0c.hex_d5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GauIntegrable
import Definitions.hex_09.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProfileIntegrable
import Theorems.hex_49.hex_41.Thm_GlobalTheory_CompanionTheory_Parseval_OneDim_profile_integrable
import Theorems.hex_21.hex_60.Thm_GlobalTheory_CompanionTheory_Parseval_OneDim_wt_eq_comp
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Parseval GlobalTheory.CompanionTheory.Parseval.OneDim
open GlobalTheory.CompanionTheory.Parseval
namespace GlobalTheory.CompanionTheory.Parseval.OneDim
theorem _root_.solution (a l : ℝ) (ha : 0 < a) : Integrable (wt a l) := by
  have h1 := profile_integrable.comp_div ha.ne'
  have h2 := h1.comp_sub_right l
  exact h2.congr (Filter.Eventually.of_forall fun ζ => (wt_eq_comp a l ζ ha).symm)
end GlobalTheory.CompanionTheory.Parseval.OneDim
