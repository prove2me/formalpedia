-- Prove2me | Theorems.hex_1a.hex_e9.Thm_V7_Stage3BelowTwoS3F_primalState_succ
-- name    : V7.Stage3BelowTwoS3F.primalState_succ
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T15:35:27.082406+00:00
-- url     : https://prove2.me/theorems/1ae9929b-979c-581e-a9ca-f98beea5ec9a
-- title:
--   Stage3 Below Two S3 F: primal State succ
-- statement:
--   The Stage3 Below Two S3 F construction uses the primal State succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage3BelowTwoS3F/PrimalTrajectory.lean#L26-L35
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage3BelowTwoS3F/PrimalTrajectory.lean#L26-L35

import Definitions.hex_d1.hex_99.Def_V7_Proofs_Stage3BelowTwoS3F_Coefficients
import Definitions.hex_ca.hex_35.Def_V7_Proofs_Stage3BelowTwoS3F_PrimalTrajectory
set_option autoImplicit true
open V7 V7.Stage3BelowTwoS3F

theorem V7.Stage3BelowTwoS3F.primalState_succ (p : ℝ) (n k : ℕ) (oracle : PairOracle d) :
    primalState p n oracle (k + 1) =
      let old := primalState p n oracle k
      let sNext := old.s - increment n k • oracle.gradient old.x
      let vNext := belowMirrorMap p sNext
      let xNext :=
        (weight n k / weight n (k + 1)) • old.x +
        (increment n (k + 1) / weight n (k + 1)) • vNext +
        (increment n k / weight n (k + 1)) • (vNext - old.v)
      ⟨sNext, vNext, xNext⟩ := by sorry
