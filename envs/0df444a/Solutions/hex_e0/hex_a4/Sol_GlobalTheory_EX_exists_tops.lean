-- Prove2me | solution 1 for GlobalTheory.EX.exists_tops
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T07:26:41.860229+00:00
-- url     : https://prove2.me/submissions/6f3db036-aeed-497b-8992-44770c0952ff

import Mathlib
import Definitions.hex_20.hex_27.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LogCondLeThree
import Definitions.hex_d5.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ClassC0PrimeExceedsSplitBound
import Definitions.hex_2a.hex_79.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_BernEqProd
import Definitions.hex_a4.hex_17.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TopsChoice
import Theorems.hex_5d.hex_d1.Thm_GlobalTheory_EX_TopsOfHost_topsChoice_of
import Theorems.hex_cc.hex_7b.Thm_GlobalTheory_topsChoice


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.EX
namespace GlobalTheory.EX
theorem _root_.solution : TopsChoice := TopsOfHost.topsChoice_of GlobalTheory.topsChoice
end GlobalTheory.EX
