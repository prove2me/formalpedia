-- Prove2me | Theorems.hex_3f.hex_2e.Thm_ChalmersZiegler2026_kusner_false
-- name    : ChalmersZiegler2026.kusner_false
-- status  : Open
-- author  : @Meshaal Alenezi
-- created : 2026-12-15T20:26:14.46106+00:00
-- url     : https://prove2.me/theorems/3f2ee136-4188-51db-abea-4368e46d13d7
-- title:
--   Kusner's conjecture fails for p = 1
-- statement:
--   For some d > 0 there is an l1 equilateral set in R^d with more than 2d points.
-- source:
--   L. R. Chalmers and A. S. Ziegler, Kusner's conjecture is false for p = 1: Equilateral sets beyond every linear bound, arXiv:2612.20038 (2026), Introduction, after Theorem 1.1

import Definitions.hex_9e.hex_db.Def_ChalmersZiegler2026_Defs
import Mathlib

namespace ChalmersZiegler2026


theorem kusner_false : ∃ d : ℕ, 0 < d ∧ ∃ A : Finset (Fin d → ℝ),
    IsL1Equilateral A ∧ 2 * d < A.card := by
  sorry

end ChalmersZiegler2026
