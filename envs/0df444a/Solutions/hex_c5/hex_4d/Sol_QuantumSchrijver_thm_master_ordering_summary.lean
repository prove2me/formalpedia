-- Prove2me | solution 1 for QuantumSchrijver.thm_master_ordering_summary
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T03:43:31.075746+00:00
-- url     : https://prove2.me/submissions/dba1e45a-b0e5-4766-a796-b90dcdab341e

import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

theorem solution :
    (4 : Int) * 256 < 421 * 3 ∧
    (421 : Int) * 3 < 5 * 256 ∧
    (5 : Int) * 4 < 7 * 3 ∧
    (7 : Int) * 27 < 52 * 4 ∧
    (52 : Int) < 2 * 27 := by
  norm_num
