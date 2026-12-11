-- Prove2me | solution 1 for QuantumSchrijver.thm_q3_rank2_cubic_factor
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T03:43:14.829171+00:00
-- url     : https://prove2.me/submissions/52ec36bf-dcdb-40f2-9554-b286d92139a9

import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

theorem solution (s S : Int) :
    S * (S * S) - 3 * (S * (s * s)) - 2 * (s * (s * s)) =
      (S - 2 * s) * ((S + s) * (S + s)) := by
  ring
