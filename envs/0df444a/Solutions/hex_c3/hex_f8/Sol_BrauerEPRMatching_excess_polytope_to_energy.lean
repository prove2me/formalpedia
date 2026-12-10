-- Prove2me | solution 1 for BrauerEPRMatching.excess_polytope_to_energy
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T05:49:53.696502+00:00
-- url     : https://prove2.me/submissions/2bad5b70-188c-4dd5-9180-7ce460b0a303

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

theorem solution (d sum_dy cardF r : Int)
    (h_excess : sum_dy - cardF ≤ (d - 1) * r) :
    sum_dy ≤ cardF + (d - 1) * r := by linarith
