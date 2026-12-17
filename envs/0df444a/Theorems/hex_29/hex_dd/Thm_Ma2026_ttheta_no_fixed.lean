-- Prove2me | Theorems.hex_29.hex_dd.Thm_Ma2026_ttheta_no_fixed
-- name    : Ma2026.ttheta_no_fixed
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T07:12:46.70549+00:00
-- url     : https://prove2.me/theorems/29dd5f4f-08e5-5957-91f7-01de8a6dde8e
-- title:
--   det(I - T_theta) = 2 - 2 cos theta, so T_theta fixes no nonzero vector for 0 < theta <= pi
-- statement:
--   For every theta, det(I - T_theta) = 2 - 2 cos theta; hence for 0 < theta <= pi the only vector x with T_theta x = x is x = 0.
-- source:
--   S. Ma, Minimal real symmetric majorants of Hermitian matrices with applications to Gaussian quantum states, arXiv:2612.24548 (2026), Proof of Theorem 6

import Definitions.hex_1e.hex_22.Def_Ma2026_Defs
import Mathlib

namespace Ma2026

open Matrix
open scoped ComplexOrder

theorem ttheta_no_fixed (θ : ℝ) :
    (1 - Ttheta θ).det = 2 - 2 * Real.cos θ ∧
      (0 < θ → θ ≤ Real.pi → ∀ x : Fin 4 → ℝ, Ttheta θ *ᵥ x = x → x = 0) := by
  sorry

end Ma2026
