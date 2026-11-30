-- Prove2me | Theorems.hex_30.hex_e8.Thm_O3_stage9Execution_theta_denominators_pos
-- name    : O3.stage9Execution_theta_denominators_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:43:37.645165+00:00
-- url     : https://prove2.me/theorems/30e87f6f-a2f8-573e-9454-ef241950e832
-- title:
--   O3: stage9 Execution theta denominators pos
-- statement:
--   The O3 construction uses the stage9 Execution theta denominators pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage9Execution.lean#L139-L143
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage9Execution.lean#L139-L143

import Definitions.hex_c9.hex_84.Def_O3_Stage9Theta
import Definitions.hex_0e.hex_94.Def_O3_Stage9Telescoping
import Definitions.hex_8f.hex_cd.Def_O3_Stage2RouteC
import Definitions.hex_49.hex_c2.Def_O3_Stage2RouteD
import Definitions.hex_a5.hex_2e.Def_O3_Stage9Execution
set_option autoImplicit true
open scoped BigOperators
open O3

theorem O3.stage9Execution_theta_denominators_pos {d : ℕ} (n i : ℕ)
    (oracle : PairOracle d) (M : ℝ) (U : Vec d) :
    0 < (stage9ExecutionConfig n oracle M U).theta i ∧
      0 < 2 * (stage9ExecutionConfig n oracle M U).theta i - 1 := by sorry
