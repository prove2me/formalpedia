-- Prove2me | Theorems.hex_13.hex_d6.Thm_V7_Stage1E03_evaluateChecks_ok_iff
-- name    : V7.Stage1E03.evaluateChecks_ok_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T16:20:18.414726+00:00
-- url     : https://prove2.me/theorems/13d6a883-7496-408c-b337-66bc58a2b002
-- title:
--   Stage1 E03: evaluate Checks ok iff
-- statement:
--   The Stage1 E03 construction uses the evaluate Checks ok iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage1E03/Ledger.lean#L29-L64
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage1E03/Ledger.lean#L29-L64

import Definitions.hex_39.hex_0c.Def_V7_Proofs_Stage1E03_Machine
import Definitions.hex_bb.hex_7f.Def_V7_Proofs_Stage1E03_Ledger
set_option autoImplicit true
open V7
open V7.Stage1E03

theorem V7.Stage1E03.evaluateChecks_ok_iff (p M : ℝ) :
    ∀ (checks passed : List (ObservableGuardCheck d)),
      evaluateChecks p M checks = .ok passed ↔
        passed = checks ∧ ∀ check ∈ checks, CheckHolds p M check := by sorry
