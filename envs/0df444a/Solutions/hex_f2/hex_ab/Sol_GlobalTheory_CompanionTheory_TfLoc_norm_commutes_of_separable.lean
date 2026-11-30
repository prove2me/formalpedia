-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TfLoc.norm_commutes_of_separable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T11:38:51.15681+00:00
-- url     : https://prove2.me/submissions/71435895-c9d1-434d-b9f6-32925afa555f

import Mathlib
import Definitions.hex_ca.hex_05.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_IntegralUnitBaseChange_Development
import Definitions.hex_da.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormCommutesSeparableHolds
import Theorems.hex_70.hex_8b.Thm_GlobalTheory_CompanionTheory_TfLoc_commute_of_normGL_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial PositivityTheory.Rg.Tf.Loc
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TfLoc
namespace GlobalTheory.CompanionTheory.TfLoc
theorem _root_.solution : PositivityTheory.Rg.Tf.Loc.A1 → PositivityTheory.Rg.Tf.Loc.A2 := by
  intro hA1 k E _ _ _ _ _ _ _ _ _ _ _ _ _ σ _ n δ γ hN hsep
  have hc := commute_of_normGL_eq σ δ γ hN
  exact ⟨hc, hA1 E n _ hsep _ hc⟩
end GlobalTheory.CompanionTheory.TfLoc
