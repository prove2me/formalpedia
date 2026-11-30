-- Prove2me | Theorems.hex_08.hex_6d.Thm_O3_ogmgExecutionTrace_final_iterate_queried
-- name    : O3.ogmgExecutionTrace_final_iterate_queried
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:44:03.886338+00:00
-- url     : https://prove2.me/theorems/086daaf1-baf2-5e0d-bc14-5a6d389c8130
-- title:
--   O3: ogmg Execution Trace final iterate queried
-- statement:
--   For a nonzero horizon, `u_n` is one of the newly queried iterates.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage9Execution.lean#L262-L273
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage9Execution.lean#L262-L273

import Definitions.hex_c9.hex_84.Def_O3_Stage9Theta
import Definitions.hex_0e.hex_94.Def_O3_Stage9Telescoping
import Definitions.hex_8f.hex_cd.Def_O3_Stage2RouteC
import Definitions.hex_49.hex_c2.Def_O3_Stage2RouteD
import Definitions.hex_a5.hex_2e.Def_O3_Stage9Execution
set_option autoImplicit true
open scoped BigOperators
open O3

theorem O3.ogmgExecutionTrace_final_iterate_queried (cfg : OGMGExecutionConfig d)
    (hn : 1 ≤ cfg.horizon) :
    WasQueried (ogmgExecutionTrace cfg) (ogmgState cfg cfg.horizon).current := by sorry
