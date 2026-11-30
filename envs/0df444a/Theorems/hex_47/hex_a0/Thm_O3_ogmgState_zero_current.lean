-- Prove2me | Theorems.hex_47.hex_a0.Thm_O3_ogmgState_zero_current
-- name    : O3.ogmgState_zero_current
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:13:14.589367+00:00
-- url     : https://prove2.me/theorems/47a02968-0e89-4e43-83cc-4b89d3729d7c
-- title:
--   O3: ogmg State zero current
-- statement:
--   The O3 construction uses the ogmg State zero current property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage9Execution.lean#L87-L88
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage9Execution.lean#L87-L88

import Definitions.hex_c9.hex_84.Def_O3_Stage9Theta
import Definitions.hex_0e.hex_94.Def_O3_Stage9Telescoping
import Definitions.hex_8f.hex_cd.Def_O3_Stage2RouteC
import Definitions.hex_49.hex_c2.Def_O3_Stage2RouteD
import Definitions.hex_a5.hex_2e.Def_O3_Stage9Execution
set_option autoImplicit true
open scoped BigOperators
open O3

theorem O3.ogmgState_zero_current (cfg : OGMGExecutionConfig d) :
    (ogmgState cfg 0).current = cfg.U := by sorry

attribute [defeq] O3.ogmgState_zero_current
