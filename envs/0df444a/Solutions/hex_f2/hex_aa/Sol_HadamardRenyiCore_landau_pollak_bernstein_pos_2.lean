-- Prove2me | solution 2 for HadamardRenyiCore.landau_pollak_bernstein_pos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T21:04:27.132456+00:00
-- url     : https://prove2.me/submissions/6c8e3644-a084-44a2-9586-d431d8b31f6d

import Definitions.hex_f5.hex_e7.Def_HadamardRenyiCore_996SP0

open HadamardRenyiCore

theorem solution (s k d : Int) (hs : 1 ≤ s) (hk0 : 0 ≤ k) (hkd : k ≤ d) :
    0 < bernB0 s ∧ 0 < bernB1 s ∧ 0 < bernB2 s ∧ 0 < bernB3 s ∧
    0 ≤ bernB0 s * ((d - k) * (d - k) * (d - k))
      + 3 * bernB1 s * (k * (d - k) * (d - k))
      + 3 * bernB2 s * (k * k * (d - k))
      + bernB3 s * (k * k * k) := by
  have hs0 : 0 ≤ s := by omega
  have hs2 : 1 ≤ s * s := by
    have : 1 * 1 ≤ s * s := Int.mul_le_mul hs hs (by omega) hs0
    omega
  have hs3 : 1 ≤ s * s * s := by
    have : 1 * 1 ≤ (s * s) * s := Int.mul_le_mul hs2 hs (by omega) (by omega)
    omega
  have h0 : 0 < bernB0 s := by unfold bernB0; omega
  have h1 : 0 < bernB1 s := by unfold bernB1; omega
  have h2 : 0 < bernB2 s := by unfold bernB2; omega
  have h3 : 0 < bernB3 s := by unfold bernB3; omega
  have hv : 0 ≤ d - k := Int.sub_nonneg.mpr hkd
  have t0 : 0 ≤ bernB0 s * ((d - k) * (d - k) * (d - k)) :=
    Int.mul_nonneg (Int.le_of_lt h0) (Int.mul_nonneg (Int.mul_nonneg hv hv) hv)
  have t1 : 0 ≤ 3 * bernB1 s * (k * (d - k) * (d - k)) :=
    Int.mul_nonneg (by omega) (Int.mul_nonneg (Int.mul_nonneg hk0 hv) hv)
  have t2 : 0 ≤ 3 * bernB2 s * (k * k * (d - k)) :=
    Int.mul_nonneg (by omega) (Int.mul_nonneg (Int.mul_nonneg hk0 hk0) hv)
  have t3 : 0 ≤ bernB3 s * (k * k * k) :=
    Int.mul_nonneg (Int.le_of_lt h3) (Int.mul_nonneg (Int.mul_nonneg hk0 hk0) hk0)
  exact ⟨h0, h1, h2, h3, by omega⟩
