-- Prove2me | Theorems.hex_2c.hex_2a.Thm_V7_Stage3BelowTwoS3F_chainChecks_ledger_prefix
-- name    : V7.Stage3BelowTwoS3F.chainChecks_ledger_prefix
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T23:59:04.32028+00:00
-- url     : https://prove2.me/theorems/2c2ab1e8-6fcf-519b-b04a-7f477803956a
-- title:
--   Stage3 Below Two S3 F: chain Checks ledger prefix
-- statement:
--   The Stage3 Below Two S3 F construction uses the chain Checks ledger prefix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage3BelowTwoS3F/Ledger.lean#L63-L94
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage3BelowTwoS3F/Ledger.lean#L63-L94

import Definitions.hex_65.hex_f6.Def_V7_Proofs_Stage3BelowTwoS3F_Semantics
import Definitions.hex_6e.hex_57.Def_V7_Proofs_Stage3BelowTwoS3F_Ledger
set_option autoImplicit true
open V7 V7.Stage3BelowTwoS3F

theorem V7.Stage3BelowTwoS3F.chainChecks_ledger_prefix (cached : CachedPair d)
    (pre suf : List (Observation d)) :
    ConsecutiveGuardLedger cached
      ⟨pre ++ suf, chainChecks cached.observation pre,
        .radius cached.observation⟩ := by sorry
