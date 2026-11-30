-- Prove2me | Theorems.hex_36.hex_e2.Thm_V7_Stage1E03_check_eq_exact_of_observations
-- name    : V7.Stage1E03.check_eq_exact_of_observations
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T15:42:20.152435+00:00
-- url     : https://prove2.me/theorems/36e20f0a-8270-594d-90b8-35038da1f777
-- title:
--   Stage1 E03: check eq exact of observations
-- statement:
--   The Stage1 E03 construction uses the check eq exact of observations property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage1E03/Semantics.lean#L122-L131
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage1E03/Semantics.lean#L122-L131

import Definitions.hex_1a.hex_70.Def_V7_Proofs_Stage1E03_Correctness
import Definitions.hex_94.hex_91.Def_V7_Proofs_Stage1E03_Semantics
set_option autoImplicit true
open V7
open V7.Stage1E03
attribute [local instance] V7.Stage1E03.semanticsPropDecidable

theorem V7.Stage1E03.check_eq_exact_of_observations (oracle : PairOracle d)
    (check : ObservableGuardCheck d)
    (hx : check.xPair = oracle.observe check.xPair.point)
    (hy : check.yPair = oracle.observe check.yPair.point) :
    check = exactGuardCheck check.kind oracle check.xPair.point check.yPair.point := by sorry
