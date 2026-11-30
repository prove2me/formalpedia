-- Prove2me | Theorems.hex_20.hex_87.Thm_O3_ogmgState_succ_previousV
-- name    : O3.ogmgState_succ_previousV
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:12:24.973645+00:00
-- url     : https://prove2.me/theorems/20878da6-d2d4-5503-bfdd-399f3dabfd6a
-- title:
--   O3: ogmg State succ previous V
-- statement:
--   The O3 construction uses the ogmg State succ previous V property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage9Execution.lean#L108-L110
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage9Execution.lean#L108-L110

import Definitions.hex_c9.hex_84.Def_O3_Stage9Theta
import Definitions.hex_0e.hex_94.Def_O3_Stage9Telescoping
import Definitions.hex_8f.hex_cd.Def_O3_Stage2RouteC
import Definitions.hex_49.hex_c2.Def_O3_Stage2RouteD
import Definitions.hex_a5.hex_2e.Def_O3_Stage9Execution
set_option autoImplicit true
open scoped BigOperators
open O3

theorem O3.ogmgState_succ_previousV (cfg : OGMGExecutionConfig d) (i : ℕ) :
    (ogmgState cfg (i + 1)).previousV = ogmgV cfg i := by sorry

attribute [defeq] O3.ogmgState_succ_previousV
