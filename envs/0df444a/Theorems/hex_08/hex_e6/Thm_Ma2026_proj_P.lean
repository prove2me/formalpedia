-- Prove2me | Theorems.hex_08.hex_e6.Thm_Ma2026_proj_P
-- name    : Ma2026.proj_P
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T06:50:17.702413+00:00
-- url     : https://prove2.me/theorems/08e68bdc-745f-5d2a-be04-1cfdc68dd1b1
-- title:
--   P = (I - iJ)/2 is an orthogonal projection whose conjugate is I - P
-- statement:
--   For a real J with J^T = -J and J^2 = -I, the complex matrix P = (I - iJ)/2 satisfies P^2 = P, P* = P and conj(P) = I - P.
-- source:
--   S. Ma, Minimal real symmetric majorants of Hermitian matrices with applications to Gaussian quantum states, arXiv:2612.24548 (2026), Proof of Theorem 5

import Definitions.hex_1e.hex_22.Def_Ma2026_Defs
import Mathlib

namespace Ma2026

open Matrix
open scoped ComplexOrder

theorem proj_P {k : Type*} [Fintype k] [DecidableEq k] (J : Matrix k k ℝ) (hJt : Jᵀ = -J)
    (hJ2 : J * J = -1) :
    let P : Matrix k k ℂ := (1 / 2 : ℂ) • (1 - Complex.I • toC J)
    P * P = P ∧ Pᴴ = P ∧ P.map star = 1 - P := by
  sorry

end Ma2026
