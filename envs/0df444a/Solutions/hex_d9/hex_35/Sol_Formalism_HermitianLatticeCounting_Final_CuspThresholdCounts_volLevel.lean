-- Prove2me | solution 1 for Formalism.HermitianLatticeCounting.Final.CuspThresholdCounts.volLevel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-24T14:15:47.414921+00:00
-- url     : https://prove2.me/submissions/54b8b34a-78f4-4704-bbe2-8ededec31414

import Definitions.hex_cd.hex_64.Def_Formalism_FlagUnipotentLattices_CuspidalityThreshold
import Definitions.hex_0f.hex_6d.Def_Formalism_FlagUnipotentLattices_MinkowskiFactorialBounds_OperatorHilbertSchmidtNorm
import Definitions.hex_f0.hex_b0.Def_Formalism_FlagUnipotentLattices_CuspThresholdBound
import Theorems.hex_9d.hex_cc.Thm_Formalism_HermitianLatticeCounting_P_volume_level


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.HermitianLatticeCounting Formalism.HermitianLatticeCounting.Final Formalism.HermitianLatticeCounting.Final.CuspThresholdCounts
namespace Formalism.HermitianLatticeCounting.Final.CuspThresholdCounts
theorem _root_.solution : Formalism.HermitianLatticeCounting.S7.VolLevel := Formalism.HermitianLatticeCounting.P.volume_level
end Formalism.HermitianLatticeCounting.Final.CuspThresholdCounts
