-- Prove2me | Theorems.hex_02.hex_b9.Thm_V7_Stage1E03_guardFails_of_not_checkHolds
-- name    : V7.Stage1E03.guardFails_of_not_checkHolds
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T15:43:03.989615+00:00
-- url     : https://prove2.me/theorems/02b9313d-3535-50fd-83b3-03fd45fb58a6
-- title:
--   Stage1 E03: guard Fails of not check Holds
-- statement:
--   The Stage1 E03 construction uses the guard Fails of not check Holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage1E03/Semantics.lean#L143-L152
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage1E03/Semantics.lean#L143-L152

import Definitions.hex_1a.hex_70.Def_V7_Proofs_Stage1E03_Correctness
import Definitions.hex_94.hex_91.Def_V7_Proofs_Stage1E03_Semantics
set_option autoImplicit true
open V7
open V7.Stage1E03
attribute [local instance] V7.Stage1E03.semanticsPropDecidable

theorem V7.Stage1E03.guardFails_of_not_checkHolds (p M : ℝ) (oracle : PairOracle d)
    (check : ObservableGuardCheck d)
    (hx : check.xPair = oracle.observe check.xPair.point)
    (hy : check.yPair = oracle.observe check.yPair.point)
    (hcheck : ¬ CheckHolds p M check) :
    GuardFails p M oracle check.failure := by sorry
