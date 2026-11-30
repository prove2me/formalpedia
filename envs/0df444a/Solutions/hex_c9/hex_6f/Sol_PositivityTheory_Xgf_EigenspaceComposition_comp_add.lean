-- Prove2me | solution 1 for PositivityTheory.Xgf.EigenspaceComposition.comp_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T23:40:31.353977+00:00
-- url     : https://prove2.me/submissions/5ede7995-f70a-417a-a55a-132f39162ed3

import Mathlib
import Definitions.hex_1e.hex_d0.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LieModel
import Definitions.hex_c4.hex_94.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_FrameBCLin

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.Xgf PositivityTheory.Xgf.EigenspaceComposition
open GlobalTheory.CompanionTheory.Ar
variable {F F' : Type} [Field F] [Field F'] (f : F →+* F') {N : ℕ} {O : Type} [CommRing O]
  (ρ : O →+* Module.End F (Fin N → F)) (ρ' : O →+* Module.End F' (Fin N → F')) (τ : O →+* F)
namespace PositivityTheory.Xgf.EigenspaceComposition
theorem _root_.solution (w w' : Fin N → F) : f ∘ (w + w') = f ∘ w + f ∘ w' := by funext i; simp
end PositivityTheory.Xgf.EigenspaceComposition
