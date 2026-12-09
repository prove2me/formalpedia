-- Prove2me | solution 1 for CriticalSparseQ2.cert_k3_2k1_minpoly
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-09T15:36:21.09266+00:00
-- url     : https://prove2.me/submissions/af5c1fdd-dec5-4117-94f0-a66bff5ea5fc

import Definitions.hex_46.hex_96.Def_CriticalSparseQ2Core_8PXTTR
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.IntervalCases

open CriticalSparseQ2

theorem solution :
    ∀ i j, i < 5 → j < 5 → intSum 5 (fun t => A_exc_plus_I i t * A_exc_quad t j) = 0 := by
  intro i j hi hj
  interval_cases i <;> interval_cases j <;> decide
