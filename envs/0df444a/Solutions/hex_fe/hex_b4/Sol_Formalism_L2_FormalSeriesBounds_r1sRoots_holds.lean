-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.r1sRoots_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T23:57:04.909261+00:00
-- url     : https://prove2.me/submissions/df9bc742-9f24-4fa4-b3a7-e2a696f5e343

import Definitions.hex_b3.hex_83.Def_Formalism_SharpRestriction_GrowthBounds_SumRescaleTySTwo
import Definitions.hex_b9.hex_04.Def_Formalism_SharpRestriction_GrowthBounds_ConstantCoeffUnshiftLogarithm
import Definitions.hex_29.hex_97.Def_Formalism_SharpRestriction_GrowthBounds_R1sExpLowHolds
import Definitions.hex_69.hex_6b.Def_Formalism_LocalToGlobal_CharacterGerms_FrobPowSmul
import Definitions.hex_2a.hex_96.Def_Formalism_LocalToGlobal_CharacterGerms_MmMulSeries
import Definitions.hex_a4.hex_11.Def_Formalism_SharpRestriction_GrowthBounds_CoeffIdentitySelfConjOfFourOpen
import Theorems.hex_b9.hex_2f.Thm_Formalism_L2_FormalSeriesBounds_rootsProd


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
namespace Formalism.L2.FormalSeriesBounds
theorem _root_.solution : RootsOfUnityProductCongruence := fun C _ V ζ hζ j f hf μ => rootsProd C V ζ hζ j f hf μ
end Formalism.L2.FormalSeriesBounds
