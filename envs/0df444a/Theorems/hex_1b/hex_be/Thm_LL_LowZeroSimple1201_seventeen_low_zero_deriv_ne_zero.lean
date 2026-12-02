-- Prove2me | Theorems.hex_1b.hex_be.Thm_LL_LowZeroSimple1201_seventeen_low_zero_deriv_ne_zero
-- name    : LL_LowZeroSimple1201.seventeen_low_zero_deriv_ne_zero
-- status  : Open
-- author  : @sthubbar
-- created : 2026-12-01T08:56:32.364874+00:00
-- url     : https://prove2.me/theorems/1bbebe55-a926-4cf2-80f6-e100053a4033
-- title:
--   The low zero near $1/2 + 0.391i$ is simple, modulus 17
-- statement:
--   For every primitive Dirichlet character $\chi$ modulo $q = 17$ and every complex $\rho$ with $L(\rho,\chi) = 0$ and $|\rho - (\tfrac12 + \tfrac{39131}{100000} i)| < \tfrac{1}{100}$, the derivative $L'(\rho,\chi)$ is nonzero. Here $q$ is a nonzero natural number; the lab file declares it in a variable block, and the statement includes it explicitly.
-- source:
--   H. A. Helfgott, The ternary Goldbach problem, arXiv:1305.2897v4, https://arxiv.org/abs/1305.2897, Section 4.6, page 56; numerical step after D. J. Platt, Computing degree 1 L-functions rigorously, PhD thesis, University of Bristol, 2011

import Mathlib

open Complex

namespace LL_LowZeroSimple1201
variable {q : ℕ} [NeZero q] in
theorem seventeen_low_zero_deriv_ne_zero (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hq : q = 17) (ρ : ℂ) (hL : DirichletCharacter.LFunction χ ρ = 0)
    (hd : ‖ρ - ⟨1 / 2, 39131 / 100000⟩‖ < 1 / 100) :
    deriv (DirichletCharacter.LFunction χ) ρ ≠ 0 := by sorry
end LL_LowZeroSimple1201
