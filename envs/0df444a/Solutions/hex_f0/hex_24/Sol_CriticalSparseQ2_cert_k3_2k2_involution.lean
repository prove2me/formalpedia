-- Prove2me | solution 1 for CriticalSparseQ2.cert_k3_2k2_involution
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-09T15:39:07.05993+00:00
-- url     : https://prove2.me/submissions/ed5a1781-9fc0-4ba3-a83c-d273ad76ecff

import Definitions.hex_46.hex_96.Def_CriticalSparseQ2Core_8PXTTR
import Mathlib.Tactic.IntervalCases

open CriticalSparseQ2

theorem solution (i j : Nat) (hi : i < 7) (hj : j < 7) :
    intSum 7 (fun t => scaledInv 3 504 U_k3_2k2 i t * scaledInv 3 504 U_k3_2k2 t j) =
    504 * 504 * delta i j := by
  interval_cases i <;> interval_cases j <;> decide
