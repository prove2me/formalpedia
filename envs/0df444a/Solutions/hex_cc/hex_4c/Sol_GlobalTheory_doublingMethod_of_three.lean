-- Prove2me | solution 1 for GlobalTheory.doublingMethod_of_three
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T22:42:31.847383+00:00
-- url     : https://prove2.me/submissions/efc2bb24-5afd-4955-9ef6-240b3cf36b3d

import Mathlib
import Definitions.hex_18.hex_f3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__SiegelEisensteinSimplePoleOfDoublingMethod_eea702fa33a2d0b6
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_87.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SiegelEisensteinContinuationAndPolesStatement
import Definitions.hex_a1.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DoublingMethodOfEisensteinFacts
import Theorems.hex_d5.hex_70.Thm_GlobalTheory_T_siegel_eisenstein_continuation_and_poles
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution : GlobalTheory.Published.CuspRapidDecay → GlobalTheory.Published.SiegelEisensteinContinuation →
    GlobalTheory.Published.SiegelEisensteinSimplePole → GlobalTheory.Published.DoublingMethod :=
  fun hC hE hP => GlobalTheory.T.siegel_eisenstein_continuation_and_poles hC (fun D V h0 a ha hI μ b hμ hb s₁ φ hφ =>
    ⟨hE D V h0 a ha hI μ b hμ hb s₁ φ hφ, fun hab => hP D V h0 a ha hI μ b hμ hb s₁ φ hφ hab⟩)
end GlobalTheory
