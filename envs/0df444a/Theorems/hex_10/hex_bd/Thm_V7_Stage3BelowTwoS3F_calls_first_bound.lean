-- Prove2me | Theorems.hex_10.hex_bd.Thm_V7_Stage3BelowTwoS3F_calls_first_bound
-- name    : V7.Stage3BelowTwoS3F.calls_first_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:45:51.898053+00:00
-- url     : https://prove2.me/theorems/10bd8483-ff1b-552b-a5d5-463a80dfe916
-- title:
--   Stage3 Below Two S3 F: calls first bound
-- statement:
--   The Stage3 Below Two S3 F construction uses the calls first bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage3BelowTwoS3F/Bounds.lean#L5-L19
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage3BelowTwoS3F/Bounds.lean#L5-L19

import Definitions.hex_84.hex_0c.Def_V7_Proofs_Stage3BelowTwoS3F_Contract
import Definitions.hex_3d.hex_d9.Def_V7_Proofs_Stage3BelowTwoS3F_Bounds
set_option autoImplicit true
open V7 V7.Stage3BelowTwoS3F

theorem V7.Stage3BelowTwoS3F.calls_first_bound (hp : 1 < p) (heps : 0 < eps)
    (hM : 0 < M) (hD : 0 < D)
    (hshape : FullShape p eps M D x0 oracle report m₁ m₂) :
    (report.calls : ℝ) ≤
      4 * Real.sqrt (M * D / ((p - 1) * eps)) + 2 := by sorry
