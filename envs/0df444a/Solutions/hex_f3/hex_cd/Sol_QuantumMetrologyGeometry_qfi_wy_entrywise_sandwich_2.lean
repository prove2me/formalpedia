-- Prove2me | solution 2 for QuantumMetrologyGeometry.qfi_wy_entrywise_sandwich
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T06:32:47.70684+00:00
-- url     : https://prove2.me/submissions/18119aa2-903b-4963-b8db-07c5d99b8914

import Definitions.hex_e9.hex_f2.Def_QuantumMetrologyGeometry_8BRT3Q
import Theorems.hex_60.hex_09.Thm_QuantumMetrologyGeometry_int_mul_self_nonneg

open QuantumMetrologyGeometry

theorem solution
    (rmin rmax a b : Int)
    (hr0 : 0 ≤ rmin) (h1 : rmin ≤ a) (h2 : a ≤ rmax)
    (h3 : rmin ≤ b) (h4 : b ≤ rmax) :
    2 * (a + b) * (a + b) ≤ 4 * (a * a + b * b) ∧
    2 * rmin * rmax * (a * a + b * b) ≤ 2 * a * b * (rmax * rmax + rmin * rmin) := by
  constructor
  · have hsq : 0 ≤ (a - b) * (a - b) := int_mul_self_nonneg (a - b)
    grind
  · have hrmax0 : 0 ≤ rmax := by omega
    have ha1 : rmax * rmin ≤ rmax * a := Int.mul_le_mul_of_nonneg_left h1 hrmax0
    have hb1 : rmin * b ≤ rmin * rmax := Int.mul_le_mul_of_nonneg_left h4 hr0
    have hf1 : 0 ≤ rmax * a - rmin * b := by grind
    have hb2 : rmax * rmin ≤ rmax * b := Int.mul_le_mul_of_nonneg_left h3 hrmax0
    have ha2 : rmin * a ≤ rmin * rmax := Int.mul_le_mul_of_nonneg_left h2 hr0
    have hf2 : 0 ≤ rmax * b - rmin * a := by grind
    have hprod : 0 ≤ (rmax * a - rmin * b) * (rmax * b - rmin * a) := Int.mul_nonneg hf1 hf2
    grind
