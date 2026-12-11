-- Prove2me | solution 1 for QuantumCoherenceGeometry.smio_catalytic_monotone_ascent_and_limit
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T12:27:53.890372+00:00
-- url     : https://prove2.me/submissions/e6153892-b95b-40b5-9e2e-0d74b5f225c5

import Theorems.hex_8f.hex_4a.Thm_QuantumCoherenceGeometry_mul_pos_int

open QuantumCoherenceGeometry

theorem solution (rp rt Z k1 k2 : Int)
    (hZ : 0 < Z) (hrp : 0 ≤ rp) (hlt : rp < rt) (hk1 : 1 ≤ k1) (hk12 : k1 < k2) :
    let n1 := (Z + rp) * k1 - Z
    let d1 := (Z + rt) * k1 - Z
    let n2 := (Z + rp) * k2 - Z
    let d2 := (Z + rt) * k2 - Z
    0 < d1 ∧
    n2 * d1 - n1 * d2 = Z * (rt - rp) * (k2 - k1) ∧
    n1 * d2 < n2 * d1 ∧
    (Z + rp) * d2 - (Z + rt) * n2 = Z * (rt - rp) ∧
    (Z + rt) * n2 < (Z + rp) * d2 := by
  have hd1_pos : 0 < (Z + rt) * k1 - Z := by
    have hge : Z + rt ≤ (Z + rt) * k1 := by
      have : 0 ≤ (Z + rt) * (k1 - 1) := Int.mul_nonneg (by omega) (by omega)
      have hrew : (Z + rt) * k1 - (Z + rt) = (Z + rt) * (k1 - 1) := by grind
      omega
    omega
  have h1 : 0 < Z * (rt - rp) := mul_pos_int hZ (by omega)
  have h2 : 0 < Z * (rt - rp) * (k2 - k1) := mul_pos_int h1 (by omega)
  have hid1 : ((Z + rp) * k2 - Z) * ((Z + rt) * k1 - Z)
      - ((Z + rp) * k1 - Z) * ((Z + rt) * k2 - Z)
      = Z * (rt - rp) * (k2 - k1) := by grind
  have hid2 : (Z + rp) * ((Z + rt) * k2 - Z) - (Z + rt) * ((Z + rp) * k2 - Z)
      = Z * (rt - rp) := by grind
  exact ⟨hd1_pos, hid1, by omega, hid2, by omega⟩
