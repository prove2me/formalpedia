-- Prove2me | solution 1 for CompanionTheory.Lime.BM.inputs2_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T17:16:38.469704+00:00
-- url     : https://prove2.me/submissions/fdcb6c47-fd2c-47e8-a0a1-0d2c919f1ab3

import Definitions.hex_22.hex_d1.Def_CompanionTheory_AutomorphicTheory_LocalBesselUniqueness_BesselModels_AmplitudeOrbitalIntegral
import Definitions.hex_d6.hex_41.Def_CompanionTheory_AutomorphicTheory_LocalBesselUniqueness_BesselModels_DoubleCosetBesselBoundOfGapConstantLe
import Definitions.hex_10.hex_40.Def_CompanionTheory_AutomorphicTheory_LocalBesselUniqueness_BesselModels_Inputs2Of
import Theorems.hex_c6.hex_80.Thm_CompanionTheory_Lime_BM_inputs


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CompanionTheory CompanionTheory.Lime CompanionTheory.Lime.BM
namespace CompanionTheory.Lime.BM
theorem _root_.solution (h : UniqGap) : Inputs2 := ⟨inputs.1, inputs.2.1, inputs.2.2.1, h⟩
end CompanionTheory.Lime.BM
