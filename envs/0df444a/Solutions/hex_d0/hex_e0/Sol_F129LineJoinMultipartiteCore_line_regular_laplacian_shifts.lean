-- Prove2me | solution 1 for F129LineJoinMultipartiteCore.line_regular_laplacian_shifts
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T20:44:12.363459+00:00
-- url     : https://prove2.me/submissions/8af6fa9e-73c0-4f6b-93e0-218d40527d42

theorem solution (k : Int) :
    ((2 * k - 2) - (-2) = 2 * k) ∧ ((2 * k - 2) + (-2) = 2 * k - 4) := by
  constructor <;> omega
