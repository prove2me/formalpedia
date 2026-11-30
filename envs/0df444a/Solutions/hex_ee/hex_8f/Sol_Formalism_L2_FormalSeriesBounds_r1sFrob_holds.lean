-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.r1sFrob_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T08:31:40.404667+00:00
-- url     : https://prove2.me/submissions/d0d0f46e-8b53-44c5-b0c2-6d8198ed0c4d

import Definitions.hex_b3.hex_83.Def_Formalism_SharpRestriction_GrowthBounds_SumRescaleTySTwo
import Definitions.hex_b9.hex_04.Def_Formalism_SharpRestriction_GrowthBounds_ConstantCoeffUnshiftLogarithm
import Definitions.hex_29.hex_97.Def_Formalism_SharpRestriction_GrowthBounds_R1sExpLowHolds
import Definitions.hex_69.hex_6b.Def_Formalism_LocalToGlobal_CharacterGerms_FrobPowSmul
import Definitions.hex_2a.hex_96.Def_Formalism_LocalToGlobal_CharacterGerms_MmMulSeries
import Definitions.hex_a4.hex_11.Def_Formalism_SharpRestriction_GrowthBounds_CoeffIdentitySelfConjOfFourOpen
import Theorems.hex_ef.hex_72.Thm_Formalism_L2_FormalSeriesBounds_frobPow_smul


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
theorem _root_.solution : PowerSeriesFrobeniusCongruence := frobPow_smul
end Formalism.L2.FormalSeriesBounds
