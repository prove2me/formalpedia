-- Prove2me | solution 1 for GlobalTheory.T.tamagawa_special_unitary_of_su
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T15:00:46.676397+00:00
-- url     : https://prove2.me/submissions/16a1fb32-4567-4107-b5fd-68cffa6fd36d

import Mathlib
import Definitions.hex_c8.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TamagawaSpecialUnitaryOfSu
import Definitions.hex_9c.hex_63.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TamagawaNumberSU_2513f84e348263d7
import Definitions.hex_2b.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TamagawaSpecialUnitary_320f37a25cd91d38
import Definitions.hex_2b.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TamagawaSpecialUnitaryOfSuStatement
import Theorems.hex_7e.hex_2c.Thm_GlobalTheory_TamUnfoldSU_tamagawaSpecialUnitary


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.Published.TamagawaNumberSU → GlobalTheory.Published.TamagawaSpecialUnitary := by
  first | exact @GlobalTheory.TamUnfoldSU.tamagawaSpecialUnitary | exact GlobalTheory.TamUnfoldSU.tamagawaSpecialUnitary | (intros; apply GlobalTheory.TamUnfoldSU.tamagawaSpecialUnitary <;> assumption)
end _root_.GlobalTheory.T
