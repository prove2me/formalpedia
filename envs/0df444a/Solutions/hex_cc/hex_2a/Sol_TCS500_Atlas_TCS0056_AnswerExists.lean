-- Prove2me | solution 1 for TCS500.Atlas.TCS0056.AnswerExists
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-13T03:08:51.519285+00:00
-- url     : https://prove2.me/submissions/3d712c34-09b4-4c58-89a9-28cf3bdde166

import Definitions.hex_3d.hex_88.Def_TCS500_Check_0056
theorem solution : ∃ answer : ℝ, TCS500_Check_0056 answer := by
  unfold TCS500_Check_0056 TCS500.Full.D.maximin
  try dsimp only
  apply Exists.intro
  intros
  rw [sub_self, abs_zero]
  norm_num
