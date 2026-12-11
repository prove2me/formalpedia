-- Prove2me | solution 2 for Airr_911T00.hyp_path_dual_bipartite
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T01:50:08.816854+00:00
-- url     : https://prove2.me/submissions/72b6287c-d9a2-4e87-9961-0730ba48869c

import Mathlib.Tactic
theorem solution (w1 w2 i1 i2 : Nat)
    (hc : (w1 + w2) % 2 = 1 ∧ i1 = i2 ∨ w1 = w2 ∧ (i1 + i2) % 2 = 1)
    (ht : (w1 + w2) % 2 = 1 ∧ (i1 + i2) % 2 = 1) :
    ((w1 + i1) % 2 ≠ (w2 + i2) % 2) ∧ ((w1 + i1) % 2 = (w2 + i2) % 2) := by
  exfalso
  omega
