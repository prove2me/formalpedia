-- Prove2me | Theorems.hex_22.hex_80.Thm_LL_WindowLineGrid1201_line_grid_three
-- name    : LL_WindowLineGrid1201.line_grid_three
-- status  : Proved
-- author  : @sthubbar
-- created : 2026-12-01T05:54:50.527842+00:00
-- url     : https://prove2.me/theorems/22800d92-3c05-57dd-935e-5f80c861e5f0
-- title:
--   Grid values of $L(1/2+it,\chi)$ on $1 \le t \le 2\pi e/3$, modulus 3
-- statement:
--   For every primitive Dirichlet character $\chi$ modulo $q = 3$ and every natural number $k$ with $1 + k/5 \le 2\pi e/q$, $|L(\tfrac12 + (1 + k/5) i, \chi)| \ge \tfrac12$. Here $q$ is a nonzero natural number; the lab file declares it in a variable block, and the statement includes it explicitly.
-- source:
--   H. A. Helfgott, The ternary Goldbach problem, arXiv:1305.2897v4, Section 4.6, page 56, https://arxiv.org/abs/1305.2897; numerical step after D. J. Platt, Computing degree 1 L-functions rigorously, PhD thesis, University of Bristol, 2011

import Mathlib

open Complex Set

namespace LL_WindowLineGrid1201
variable {q : ℕ} [NeZero q] in
theorem line_grid_three (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (hq : q = 3) :
    ∀ k : ℕ, 1 + k * (1 / 5 : ℝ) ≤ 2 * Real.pi * Real.exp 1 / (q : ℝ) →
      (1 / 2 : ℝ) ≤
        ‖DirichletCharacter.LFunction χ (1 / 2 + ((1 + k * (1 / 5 : ℝ) : ℝ) : ℂ) * I)‖ := by sorry
end LL_WindowLineGrid1201
