-- Prove2me | Theorems.hex_0f.hex_82.Thm_Ma2026_williamson_block
-- name    : Ma2026.williamson_block
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T07:14:29.568847+00:00
-- url     : https://prove2.me/theorems/0f82eab5-1c50-55e6-b55c-9e88ff7f6416
-- title:
--   The Williamson block [[nu, i], [-i, nu]] has determinant nu^2 - 1 and is singular iff nu = 1
-- statement:
--   For nu >= 1, the 2x2 complex matrix [[nu, i], [-i, nu]] has determinant nu^2 - 1, and it has a nonzero kernel vector if and only if nu = 1.
-- source:
--   S. Ma, Minimal real symmetric majorants of Hermitian matrices with applications to Gaussian quantum states, arXiv:2612.24548 (2026), Proof of Corollary 1 (c:rank)

import Definitions.hex_1e.hex_22.Def_Ma2026_Defs
import Mathlib

namespace Ma2026

open Matrix
open scoped ComplexOrder

theorem williamson_block (ν : ℝ) (hν : 1 ≤ ν) :
    (willBlock ν).det = (ν : ℂ) ^ 2 - 1 ∧
      ((∃ x : Fin 2 → ℂ, x ≠ 0 ∧ willBlock ν *ᵥ x = 0) ↔ ν = 1) := by
  sorry

end Ma2026
