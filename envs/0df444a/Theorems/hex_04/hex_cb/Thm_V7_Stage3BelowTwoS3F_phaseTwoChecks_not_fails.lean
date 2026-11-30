-- Prove2me | Theorems.hex_04.hex_cb.Thm_V7_Stage3BelowTwoS3F_phaseTwoChecks_not_fails
-- name    : V7.Stage3BelowTwoS3F.phaseTwoChecks_not_fails
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:39:59.935645+00:00
-- url     : https://prove2.me/theorems/04cb0611-877b-5833-a1c5-fc91c1941832
-- title:
--   Stage3 Below Two S3 F: phase Two Checks not fails
-- statement:
--   The Stage3 Below Two S3 F construction uses the phase Two Checks not fails property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage3BelowTwoS3F/Certificate.lean#L71-L82
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage3BelowTwoS3F/Certificate.lean#L71-L82

import Definitions.hex_3e.hex_77.Def_V7_Proofs_Stage3BelowTwoS3F_AnalyticBridge
import Definitions.hex_04.hex_99.Def_V7_Proofs_Stage2_GuardSoundness
import Definitions.hex_a4.hex_25.Def_V7_Proofs_Stage3BelowTwoS3F_Certificate
set_option autoImplicit true
open V7 V7.Stage3BelowTwoS3F

theorem V7.Stage3BelowTwoS3F.phaseTwoChecks_not_fails (p M eps D : ℝ) (x0 : Point d)
    (oracle : PairOracle d) (m : ℕ)
    (hholds : ∀ k < m, cocoPairHolds p M
      (phaseTwoObs p eps M D x0 oracle k)
      (phaseTwoObs p eps M D x0 oracle (k + 1))) :
    ∀ check ∈ phaseTwoChecks p eps M D x0 oracle m,
      ¬ GuardFails p M oracle check.failure := by sorry
