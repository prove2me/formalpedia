-- Prove2me | solution 1 for BrauerEPRMatching.quantum_product_advantage_gap
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T05:57:55.513952+00:00
-- url     : https://prove2.me/submissions/e589d5f3-0aa4-4f5f-aabc-f19118458d68

import Mathlib.Tactic

theorem solution (d : Int) (hd : 3 ≤ d) :
    2 < d := by
  omega
