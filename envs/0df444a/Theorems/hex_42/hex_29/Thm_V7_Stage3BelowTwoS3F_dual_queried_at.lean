-- Prove2me | Theorems.hex_42.hex_29.Thm_V7_Stage3BelowTwoS3F_dual_queried_at
-- name    : V7.Stage3BelowTwoS3F.dual_queried_at
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T15:56:50.815416+00:00
-- url     : https://prove2.me/theorems/4229b2f1-2cf9-4987-951b-8d343cf68e81
-- title:
--   Stage3 Below Two S3 F: dual queried at
-- statement:
--   The Stage3 Below Two S3 F construction uses the dual queried at property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage3BelowTwoS3F/DualTrajectory.lean#L119-L123
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage3BelowTwoS3F/DualTrajectory.lean#L119-L123

import Definitions.hex_ca.hex_35.Def_V7_Proofs_Stage3BelowTwoS3F_PrimalTrajectory
import Definitions.hex_7f.hex_7f.Def_V7_Proofs_Stage3BelowTwoS3F_DualTrajectory
set_option autoImplicit true
open V7 V7.Stage3BelowTwoS3F

theorem V7.Stage3BelowTwoS3F.dual_queried_at (p : ℝ) (n : ℕ) (oracle : PairOracle d)
    (k : ℕ) (hk : k ≤ n) :
    QueriedAt (dualTrace p n oracle) k (dualQ p n oracle k) := by sorry
