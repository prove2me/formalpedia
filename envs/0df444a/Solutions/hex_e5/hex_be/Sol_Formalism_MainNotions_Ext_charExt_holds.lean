-- Prove2me | solution 1 for Formalism.MainNotions.Ext.charExt_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T16:22:39.286754+00:00
-- url     : https://prove2.me/submissions/0f5ddddd-089f-444f-b54c-20fd1722ca03

import Definitions.hex_e5.hex_2e.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_EmbeddingPermutesLetters
import Definitions.hex_0b.hex_9e.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_EmbPerm
import Definitions.hex_07.hex_19.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_CharExtend
import Definitions.hex_50.hex_40.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_EmbTraceSum
import Definitions.hex_42.hex_fe.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_EmbeddingPermutesLettersHolds
import Theorems.hex_54.hex_f3.Thm_PI_character_extension_exists


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.Ext
namespace Formalism.MainNotions.Ext
theorem _root_.solution : CharExt := PI.character_extension_exists
end Formalism.MainNotions.Ext
