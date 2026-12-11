-- Prove2me | solution 1 for FrechetJordanPetzMlsi.thm04_hinf_universal_half_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T09:36:58.380023+00:00
-- url     : https://prove2.me/submissions/bb22be37-31d8-4e64-bc58-9336cfd1958d

theorem solution (N pj pk D : Int)
    (hN : N >= 2) (hpj : pj >= 0) (hpk : pk >= 0) :
    2 * D + N * (pj + pk) >= 2 * D /\
    (pj + pk > 0 -> 2 * D + N * (pj + pk) > 2 * D) := by
  have hsum : pj + pk >= 0 := by omega
  have hmul : N * (pj + pk) >= 0 := Int.mul_nonneg (by omega) hsum
  refine ⟨by omega, ?_⟩
  intro hpos
  have hmul2 : N * (pj + pk) > 0 := Int.mul_pos (by omega) hpos
  omega
