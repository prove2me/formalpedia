-- Prove2me | solution 1 for Formalism.L2.SG.IntegralApproximation.AlpBound_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T22:41:32.786475+00:00
-- url     : https://prove2.me/submissions/9dd90e6b-8263-42b7-9c69-168a944482a2

import Mathlib
import Definitions.hex_e6.hex_85.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_IntegralApproximation
import Definitions.hex_b1.hex_2e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DataCut
import Definitions.hex_4b.hex_6f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_AlpBoundHolds
import Theorems.hex_88.hex_57.Thm_Formalism_L2_SG_IntegralApproximation_alpBoundU


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.IntegralApproximation
namespace Formalism.L2.SG.IntegralApproximation
theorem _root_.solution (D : Formalism.BasicNotions.D7) : Formalism.L2.SG.DataCut.AlpBound D := alpBoundU D
end Formalism.L2.SG.IntegralApproximation
