-- Prove2me | Theorems.hex_25.hex_cd.Thm_LL_LDiskDeriv1201_thirteen_L_diff_ge
-- name    : LL_LDiskDeriv1201.thirteen_L_diff_ge
-- status  : Open
-- author  : @sthubbar
-- created : 2026-12-01T05:54:29.501332+00:00
-- url     : https://prove2.me/theorems/25cdd8c1-74cf-55eb-9d2d-130d482432e0
-- title:
--   Difference of two values of $L(s,\chi)$ near a low zero, modulus 13
-- statement:
--   Let $\chi$ be a primitive Dirichlet character modulo $q = 13$ such that $L(\rho_0, \chi) = 0$ for some $\rho_0$ with $|\rho_0 - c| < \tfrac{1}{100}$, where $c = \tfrac12 + 0.88396\, i$. Then $|L(c + \tfrac{1}{100}, \chi) - L(c, \chi)| \ge \tfrac{6}{1000}$. Here $q$ is a nonzero natural number; the lab file declares it in a variable block, and the statement includes it explicitly.
-- source:
--   H. A. Helfgott, The ternary Goldbach problem, arXiv:1305.2897v4, Section 4.6, page 56, https://arxiv.org/abs/1305.2897; numerical step after D. J. Platt, Computing degree 1 L-functions rigorously, PhD thesis, University of Bristol, 2011

import Mathlib

open Complex Metric

namespace LL_LDiskDeriv1201
variable {q : ℕ} [NeZero q] in
theorem thirteen_L_diff_ge (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hq : q = 13) (ρ₀ : ℂ) (hL : DirichletCharacter.LFunction χ ρ₀ = 0)
    (hd : ‖ρ₀ - ⟨1 / 2, 88396 / 100000⟩‖ < 1 / 100) :
    6 / 1000 ≤ ‖DirichletCharacter.LFunction χ ⟨51 / 100, 88396 / 100000⟩ -
      DirichletCharacter.LFunction χ ⟨1 / 2, 88396 / 100000⟩‖ := by sorry
end LL_LDiskDeriv1201
