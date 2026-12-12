-- Prove2me | solution 1 for Airr_801954.SignedHermitianBN.c5_hadamard_vs_dnn_separation
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T00:05:24.294991+00:00
-- url     : https://prove2.me/submissions/a64a397f-10d4-4ba9-8db3-7b88c5de745e

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

theorem solution : (15 : Int) ^ 2 < 7 ^ 2 * 5 := by norm_num
