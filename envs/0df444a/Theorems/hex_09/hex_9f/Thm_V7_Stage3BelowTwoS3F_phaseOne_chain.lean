-- Prove2me | Theorems.hex_09.hex_9f.Thm_V7_Stage3BelowTwoS3F_phaseOne_chain
-- name    : V7.Stage3BelowTwoS3F.phaseOne_chain
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T15:58:25.779154+00:00
-- url     : https://prove2.me/theorems/099f8a5f-8d1e-5f54-a88d-5b84b3381a45
-- title:
--   Stage3 Below Two S3 F: phase One chain
-- statement:
--   The Stage3 Below Two S3 F construction uses the phase One chain property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage3BelowTwoS3F/Ledger.lean#L169-L179
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage3BelowTwoS3F/Ledger.lean#L169-L179

import Definitions.hex_65.hex_f6.Def_V7_Proofs_Stage3BelowTwoS3F_Semantics
import Definitions.hex_6e.hex_57.Def_V7_Proofs_Stage3BelowTwoS3F_Ledger
set_option autoImplicit true
open V7 V7.Stage3BelowTwoS3F

theorem V7.Stage3BelowTwoS3F.phaseOne_chain (p eps M D : ℝ) (x0 : Point d)
    (oracle : PairOracle d) (m : ℕ) :
    chainChecks (phaseOneObs p eps M D x0 oracle 0)
      (phaseOneNewTrace p eps M D x0 oracle m) =
        phaseOneChecks p eps M D x0 oracle m := by sorry
