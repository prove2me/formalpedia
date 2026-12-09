-- Prove2me | solution 1 for CartanSymmetricSpaceSync.beta_ge2_grassmannian_strict_pos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T07:39:14.186837+00:00
-- url     : https://prove2.me/submissions/c8dd3792-4587-4c6d-b561-5535291b2ac1

theorem solution
    (beta S R : Int) (hbeta : 2 ≤ beta) (hS : 0 < S) (hR : 0 ≤ R) :
    0 < 4 * beta * (S * S) + 4 * (beta - 2) * R := by
  have hS2 : 0 < S * S := Int.mul_pos hS hS
  have h1 : 0 < 4 * beta * (S * S) := Int.mul_pos (by omega) hS2
  have h2 : 0 ≤ 4 * (beta - 2) * R := Int.mul_nonneg (by omega) hR
  omega
