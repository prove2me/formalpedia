-- Prove2me | solution 1 for QuantumSynapticPlasticity.T27_monotonic_purification_above_tricritical
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T23:53:09.176843+00:00
-- url     : https://prove2.me/submissions/a7a41342-e59b-4824-84bb-08c0acde0c78

import Theorems.hex_98.hex_1c.Thm_QuantumSynapticPlasticity_mul_nonneg_int
import Theorems.hex_cb.hex_e9.Thm_QuantumSynapticPlasticity_mul_pos_int

open QuantumSynapticPlasticity

theorem solution (u2 a2 q D : Int)
    (htri : 2 * a2 ≤ u2) (ha2 : 0 < a2) (hq : 0 < q) (hD : q ≤ D) :
    0 < D * u2 - 2 * a2 * (D - q) := by
  have h1 : 2 * a2 * D ≤ D * u2 := by
    have hd := mul_nonneg_int (by omega : 0 ≤ D) (by omega : 0 ≤ u2 - 2 * a2)
    rw [Int.mul_sub, Int.mul_comm D (2 * a2)] at hd
    omega
  have h2 : 0 < 2 * a2 * q := mul_pos_int (by omega) hq
  rw [Int.mul_sub]
  omega
