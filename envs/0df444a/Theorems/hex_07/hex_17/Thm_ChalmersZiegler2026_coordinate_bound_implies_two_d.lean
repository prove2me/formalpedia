-- Prove2me | Theorems.hex_07.hex_17.Thm_ChalmersZiegler2026_coordinate_bound_implies_two_d
-- name    : ChalmersZiegler2026.coordinate_bound_implies_two_d
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-15T20:28:01.497461+00:00
-- url     : https://prove2.me/theorems/07174451-5d5f-5344-8bea-e5a8c8ec9218
-- title:
--   If each coordinate contributed at most n - 1 then n <= 2d
-- statement:
--   If an l1 equilateral set of n >= 2 points has every coordinate contributing at most 2(n - 1) over ordered pairs (n - 1 over unordered pairs), then n <= 2d.
-- source:
--   L. R. Chalmers and A. S. Ziegler, Kusner's conjecture is false for p = 1: Equilateral sets beyond every linear bound, arXiv:2612.20038 (2026), Introduction (averaging argument)

import Definitions.hex_9e.hex_db.Def_ChalmersZiegler2026_Defs
import Mathlib

namespace ChalmersZiegler2026


theorem coordinate_bound_implies_two_d {d : ℕ} (A : Finset (Fin d → ℝ))
    (hA : IsL1Equilateral A) (h2 : 2 ≤ A.card)
    (hcoord : ∀ j, ∑ p ∈ A.offDiag, |p.1 j - p.2 j| ≤ 2 * ((A.card : ℝ) - 1)) :
    A.card ≤ 2 * d := by
  sorry

end ChalmersZiegler2026
