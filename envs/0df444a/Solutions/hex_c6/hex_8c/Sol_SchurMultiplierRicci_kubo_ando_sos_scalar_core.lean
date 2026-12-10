-- Prove2me | solution 1 for SchurMultiplierRicci.kubo_ando_sos_scalar_core
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T00:06:50.060926+00:00
-- url     : https://prove2.me/submissions/72f3a6a0-ee25-49bf-a4e2-b0b822d3a0fd

theorem solution (k b R C2 : Int)
    (hk : 0 ≤ k) (hcontr : k * (R * R) ≤ C2) :
    k * (b * b) ≤ C2 + 2 * k * ((b - R) * b) := by
  have hsq : 0 ≤ (b - R) * (b - R) := by
    by_cases h : 0 ≤ b - R
    · exact Int.mul_nonneg h h
    · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  have hksq : 0 ≤ k * ((b - R) * (b - R)) := Int.mul_nonneg hk hsq
  have hid : k * ((b - R) * (b - R)) + (C2 - k * (R * R)) =
      C2 + 2 * k * ((b - R) * b) - k * (b * b) := by
    grind
  omega
