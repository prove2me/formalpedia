-- Prove2me | solution 1 for Airr_801954.SignedHermitianBN.dnn_n2_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T00:08:25.940948+00:00
-- url     : https://prove2.me/submissions/a6363683-09f9-45db-86dd-27624e7be625

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

theorem solution (s : Int) :
    1 ≤ 2 * s ^ 2 + 2 * (1 - s) ^ 2 := by
  nlinarith [sq_nonneg (2 * s - 1)]
