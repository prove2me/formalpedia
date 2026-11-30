-- Prove2me | Theorems.hex_34.hex_6c.Thm_V7_Stage3BelowTwoS3F_chainChecks_data_exact_prefix
-- name    : V7.Stage3BelowTwoS3F.chainChecks_data_exact_prefix
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T23:10:18.267886+00:00
-- url     : https://prove2.me/theorems/346c0491-70e5-596e-8508-1b5bdbe80cb1
-- title:
--   Stage3 Below Two S3 F: chain Checks data exact prefix
-- statement:
--   The Stage3 Below Two S3 F construction uses the chain Checks data exact prefix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage3BelowTwoS3F/Ledger.lean#L125-L142
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage3BelowTwoS3F/Ledger.lean#L125-L142

import Definitions.hex_65.hex_f6.Def_V7_Proofs_Stage3BelowTwoS3F_Semantics
import Definitions.hex_6e.hex_57.Def_V7_Proofs_Stage3BelowTwoS3F_Ledger
set_option autoImplicit true
open V7 V7.Stage3BelowTwoS3F

theorem V7.Stage3BelowTwoS3F.chainChecks_data_exact_prefix (cached : CachedPair d)
    (oracle : PairOracle d) (pre suf : List (Observation d))
    (hcached : cached.observation = oracle.observe cached.observation.point)
    (hpre : TraceExact oracle pre) :
    GuardDataExact cached oracle
      ⟨pre ++ suf, chainChecks cached.observation pre,
        .radius cached.observation⟩ := by sorry
