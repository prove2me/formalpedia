-- Prove2me | Theorems.hex_1f.hex_2c.Thm_V7_Stage3BelowTwoS3F_antiDiagonal_alpha
-- name    : V7.Stage3BelowTwoS3F.antiDiagonal_alpha
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T15:55:24.646389+00:00
-- url     : https://prove2.me/theorems/1f2cab54-346f-5ebd-9390-f355eb8e27c4
-- title:
--   Stage3 Below Two S3 F: anti Diagonal alpha
-- statement:
--   The Stage3 Below Two S3 F construction uses the anti Diagonal alpha property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage3BelowTwoS3F/DualTrajectory.lean#L59-L75
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage3BelowTwoS3F/DualTrajectory.lean#L59-L75

import Definitions.hex_ca.hex_35.Def_V7_Proofs_Stage3BelowTwoS3F_PrimalTrajectory
import Definitions.hex_7f.hex_7f.Def_V7_Proofs_Stage3BelowTwoS3F_DualTrajectory
set_option autoImplicit true
open V7 V7.Stage3BelowTwoS3F

theorem V7.Stage3BelowTwoS3F.antiDiagonal_alpha (n k : ℕ) (hk : k < n) (Z : VectorSeq d) :
    weightedSum (k + 1) (fun i => alpha n (n - i) (n - 1 - k)) Z =
      increment n (n - 1 - k) • Z k := by sorry
