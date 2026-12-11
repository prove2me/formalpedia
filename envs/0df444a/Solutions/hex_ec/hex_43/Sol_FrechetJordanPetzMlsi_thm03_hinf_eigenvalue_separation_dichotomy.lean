-- Prove2me | solution 1 for FrechetJordanPetzMlsi.thm03_hinf_eigenvalue_separation_dichotomy
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T09:36:41.810698+00:00
-- url     : https://prove2.me/submissions/eb121133-0d33-4a45-99c3-c37f8b62c09e

theorem solution (N : Int) (hN : N >= 3) :
    (2 < N + 2) /\ (N + 2 < 2 * N) /\ (N * N - 2 * N >= 3) := by
  have h1 : N - 2 >= 1 := by omega
  have h2 : N * (N - 2) >= 3 * 1 := Int.mul_le_mul hN h1 (by omega) (by omega)
  have h3 : N * N - 2 * N = N * (N - 2) := by grind
  omega
