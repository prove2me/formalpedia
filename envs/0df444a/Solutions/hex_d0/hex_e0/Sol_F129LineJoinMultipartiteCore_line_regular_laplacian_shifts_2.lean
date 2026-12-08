-- Prove2me | solution 2 for F129LineJoinMultipartiteCore.line_regular_laplacian_shifts
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-08T21:18:07.782283+00:00
-- url     : https://prove2.me/submissions/10e9601f-b36d-494e-94fa-34835a1ffd39

import Mathlib.Tactic.Ring

theorem solution (k : Int) :
    ((2 * k - 2) - (-2) = 2 * k) ∧ ((2 * k - 2) + (-2) = 2 * k - 4) := by
  constructor <;> ring
