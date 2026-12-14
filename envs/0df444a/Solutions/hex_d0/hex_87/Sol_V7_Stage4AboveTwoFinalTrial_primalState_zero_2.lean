-- Prove2me | solution 2 for V7.Stage4AboveTwoFinalTrial.primalState_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T04:47:15.959473+00:00
-- url     : https://prove2.me/submissions/4b14c76a-1714-49fd-a68a-dac5324a6416

import Mathlib
import Definitions.hex_e8.hex_a5.Def_V7_Proofs_Stage4AboveTwoFinalTrial_Coefficients
import Definitions.hex_6b.hex_b2.Def_V7_Proofs_Stage4AboveTwoFinalTrial_Trajectory
import Theorems.hex_85.hex_ec.Thm_V7_Stage3BelowTwoS3F_primalState_zero
attribute [local simp] V7.Stage3BelowTwoS3F.primalState_zero


set_option autoImplicit true
open V7 V7.Stage4AboveTwoFinalTrial
set_option maxHeartbeats 120000
theorem solution (p eta : ℝ) (n : ℕ)
    (oracle : PairOracle d) : primalState p eta n oracle 0 = ⟨0, 0, 0⟩ := by
  try intros
  first | rfl | trivial | simp | (ext; simp) | omega | norm_num | simp_all
