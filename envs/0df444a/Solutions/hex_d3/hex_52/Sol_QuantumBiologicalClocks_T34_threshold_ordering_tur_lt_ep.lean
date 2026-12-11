-- Prove2me | solution 1 for QuantumBiologicalClocks.T34_threshold_ordering_tur_lt_ep
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T07:18:44.729075+00:00
-- url     : https://prove2.me/submissions/6425d8bd-7a84-4182-b706-235d92152fb7

import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

theorem solution (Om S : Int) :
    5 * S < S + 8 * Om ↔ S < 2 * Om := by omega
