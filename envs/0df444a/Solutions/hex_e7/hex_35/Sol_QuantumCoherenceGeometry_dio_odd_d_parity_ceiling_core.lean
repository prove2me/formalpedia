-- Prove2me | solution 1 for QuantumCoherenceGeometry.dio_odd_d_parity_ceiling_core
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T12:22:04.933061+00:00
-- url     : https://prove2.me/submissions/7e703997-2efa-4306-979d-54ccc983b149

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.Ring.Int

theorem solution (d Z S : Int)
    (hd : 3 ≤ d) (hcs : Z * Z ≤ d * S) :
    (Z * Z - S) * d * (d - 1) ≤ (d - 1) * (d - 1) * (Z * Z) ∧
    (d - 1) * (d - 1) < d * (d - 1) := by
  constructor
  · have h : 0 ≤ d - 1 := by omega
    nlinarith [mul_nonneg h (sub_nonneg.2 hcs)]
  · nlinarith
