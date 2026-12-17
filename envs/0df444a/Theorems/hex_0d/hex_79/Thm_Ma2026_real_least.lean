-- Prove2me | Theorems.hex_0d.hex_79.Thm_Ma2026_real_least
-- name    : Ma2026.real_least
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T06:12:26.76102+00:00
-- url     : https://prove2.me/theorems/0d798a57-899e-54ee-a7f5-f87867287097
-- title:
--   If A = B = R is real symmetric, R is the least real majorant
-- statement:
--   For a real symmetric R, R itself is a real common majorant of R and R, and every real symmetric majorant X of R satisfies X - R positive semidefinite.
-- source:
--   S. Ma, Minimal real symmetric majorants of Hermitian matrices with applications to Gaussian quantum states, arXiv:2612.24548 (2026), Remark 1, case S = 0

import Definitions.hex_1e.hex_22.Def_Ma2026_Defs
import Mathlib

namespace Ma2026

open Matrix
open scoped ComplexOrder

theorem real_least {n : Type*} [Fintype n] [DecidableEq n] (R : Matrix n n ℝ) (hR : R.IsSymm) :
    IsRealMajorant (toC R) (toC R) R ∧
      ∀ X : Matrix n n ℝ, IsRealMajorant (toC R) (toC R) X → (X - R).PosSemidef := by
  sorry

end Ma2026
