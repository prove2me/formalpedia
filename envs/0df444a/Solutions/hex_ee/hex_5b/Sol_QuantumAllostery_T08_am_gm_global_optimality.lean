-- Prove2me | solution 1 for QuantumAllostery.T08_am_gm_global_optimality
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T03:14:59.860411+00:00
-- url     : https://prove2.me/submissions/55d76e94-e2c2-401a-a096-4b996993a4c7

import Theorems.hex_21.hex_9b.Thm_QuantumAllostery_T07_am_gm_exact_peak_identity
import Theorems.hex_2a.hex_78.Thm_QuantumAllostery_sq_nonneg_int

open QuantumAllostery

theorem solution (x a b s : Int) (hs : s * s = a * b) :
    x * (a + b + 2 * s) ≤ (a + x) * (b + x) := by
  have hsq : 0 ≤ (x - s) * (x - s) := sq_nonneg_int (x - s)
  have hid := T07_am_gm_exact_peak_identity x a b s hs
  omega
