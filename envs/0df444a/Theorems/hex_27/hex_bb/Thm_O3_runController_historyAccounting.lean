-- Prove2me | Theorems.hex_27.hex_bb.Thm_O3_runController_historyAccounting
-- name    : O3.runController_historyAccounting
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:23:18.196659+00:00
-- url     : https://prove2.me/theorems/27bb1add-3c22-5fe9-bf62-cebd9dae910a
-- title:
--   O3: run Controller history Accounting
-- statement:
--   The O3 construction uses the run Controller history Accounting property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Controller.lean#L194-L211
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Controller.lean#L194-L211

import Definitions.hex_e0.hex_87.Def_O3_Oracle
import Definitions.hex_fb.hex_11.Def_O3_Controller
set_option autoImplicit true
open O3

theorem O3.runController_historyAccounting
    (routine : TrialRoutine d) (cfg : ControllerConfig)
    {fuel : ℕ} {state : ControllerState d} (hstate : state.HistoryAccounting cfg) :
    match runController routine cfg fuel state with
    | .exhausted state' => state'.HistoryAccounting cfg
    | .success finish => finish.HistoryAccounting cfg := by sorry
