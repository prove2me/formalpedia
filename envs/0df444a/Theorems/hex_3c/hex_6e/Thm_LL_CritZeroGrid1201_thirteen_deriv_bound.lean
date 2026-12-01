-- Prove2me | Theorems.hex_3c.hex_6e.Thm_LL_CritZeroGrid1201_thirteen_deriv_bound
-- name    : LL_CritZeroGrid1201.thirteen_deriv_bound
-- status  : Open
-- author  : @sthubbar
-- created : 2026-12-01T05:55:40.474412+00:00
-- url     : https://prove2.me/theorems/3c6ef026-4ec5-5e5d-85d0-d93f8b15d4d0
-- title:
--   Derivative bound on the critical line, modulus 13
-- statement:
--   For every primitive Dirichlet character $\chi$ modulo $q = 13$ and every real $t$ with $0 \le t \le 1$, $|L'(\tfrac12 + ti, \chi)| \le \tfrac32$. Here $q$ is a nonzero natural number; the lab file declares it in a variable block, and the statement includes it explicitly.
-- source:
--   H. A. Helfgott, The ternary Goldbach problem, arXiv:1305.2897v4, Section 4.6, page 56, https://arxiv.org/abs/1305.2897; numerical step after D. J. Platt, Computing degree 1 L-functions rigorously, PhD thesis, University of Bristol, 2011

import Mathlib

open Complex Set

namespace LL_CritZeroGrid1201
variable {q : ℕ} [NeZero q] in
theorem thirteen_deriv_bound (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (hq : q = 13)
    (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ‖deriv (DirichletCharacter.LFunction χ) ⟨1 / 2, t⟩‖ ≤ 3 / 2 := by sorry
end LL_CritZeroGrid1201
