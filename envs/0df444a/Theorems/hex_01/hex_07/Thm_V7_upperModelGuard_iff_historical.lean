-- Prove2me | Theorems.hex_01.hex_07.Thm_V7_upperModelGuard_iff_historical
-- name    : V7.upperModelGuard_iff_historical
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T16:18:29.887168+00:00
-- url     : https://prove2.me/theorems/0107e8c9-d446-5037-b199-23b7b18dc6fb
-- title:
--   V7: upper Model Guard iff historical
-- statement:
--   The V7 construction uses the upper Model Guard iff historical property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/GuardAdapters.lean#L43-L50
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/GuardAdapters.lean#L43-L50

import Definitions.hex_42.hex_c2.Def_V7_Proofs_Shared
import Definitions.hex_14.hex_8d.Def_O3_Stage3Descent
import Definitions.hex_47.hex_89.Def_V7_Proofs_GuardAdapters
set_option autoImplicit true
open V7

theorem V7.upperModelGuard_iff_historical (p M : ℝ) (oracle : PairOracle d)
    (x y : Point d) :
    UpperModelGuard p M oracle x y ↔
      (O3.upperModelGuard (oracle.value x) (oracle.value y)
        (pairing (oracle.gradient x) (y - x))
        ((lpNorm p (y - x)) ^ (2 : ℕ)) M).Holds := by sorry
