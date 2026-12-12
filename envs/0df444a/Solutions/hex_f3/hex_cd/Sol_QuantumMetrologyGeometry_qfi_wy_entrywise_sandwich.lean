-- Prove2me | solution 1 for QuantumMetrologyGeometry.qfi_wy_entrywise_sandwich
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T06:26:50.919263+00:00
-- url     : https://prove2.me/submissions/c7657bfb-cbcf-4de8-b17c-d407a762e11b

import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Order.Ring.Int
import Definitions.hex_e9.hex_f2.Def_QuantumMetrologyGeometry_8BRT3Q

open QuantumMetrologyGeometry

theorem solution
    (rmin rmax a b : Int)
    (hr0 : 0 ≤ rmin) (h1 : rmin ≤ a) (h2 : a ≤ rmax)
    (h3 : rmin ≤ b) (h4 : b ≤ rmax) :
    2 * (a + b) * (a + b) ≤ 4 * (a * a + b * b) ∧
    2 * rmin * rmax * (a * a + b * b) ≤ 2 * a * b * (rmax * rmax + rmin * rmin) := by
  constructor
  · nlinarith [sq_nonneg (a - b)]
  · have ha : 0 ≤ a := by omega
    have hb : 0 ≤ b := by omega
    have hR : 0 ≤ rmax := by omega
    have k1 : 0 ≤ a * rmax - b * rmin := by nlinarith [mul_nonneg ha (sub_nonneg.2 h4), mul_nonneg hr0 (sub_nonneg.2 h4), mul_nonneg hb (sub_nonneg.2 h1)]
    have k2 : 0 ≤ b * rmax - a * rmin := by nlinarith [mul_nonneg hb (sub_nonneg.2 h2), mul_nonneg hr0 (sub_nonneg.2 h2), mul_nonneg ha (sub_nonneg.2 h3)]
    nlinarith [mul_nonneg k1 k2]
