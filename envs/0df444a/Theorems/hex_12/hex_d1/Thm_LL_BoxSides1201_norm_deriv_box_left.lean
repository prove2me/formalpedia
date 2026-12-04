-- Prove2me | Theorems.hex_12.hex_d1.Thm_LL_BoxSides1201_norm_deriv_box_left
-- name    : LL_BoxSides1201.norm_deriv_box_left
-- status  : Proved
-- author  : @sthubbar
-- created : 2026-12-01T08:56:54.07754+00:00
-- url     : https://prove2.me/theorems/12d156e7-5a04-5c6b-ba53-127232551b7a
-- title:
--   $|g'| \le 1$ on the left side of the box
-- statement:
--   Let $g(s) = (s-1)\zeta(s)$, extended to an entire function. For every complex $w$ with $\operatorname{Re} w = \tfrac12$ and $1 \le \operatorname{Im} w \le 2$, $|g'(w)| \le 1$.
-- source:
--   Lab decomposition of explicit zeta bounds for H. A. Helfgott, The ternary Goldbach problem, arXiv:1305.2897v4, https://arxiv.org/abs/1305.2897; Euler Maclaurin bounds after E. C. Titchmarsh, The Theory of the Riemann Zeta Function, Section 2.1

import Mathlib

open Real Complex

namespace LL_BoxSides1201
theorem norm_deriv_box_left (w : ℂ) (h1 : w.re = 1 / 2) (h3 : 1 ≤ w.im) (h4 : w.im ≤ 2) :
    ‖deriv (DirichletCharacter.LFunctionTrivChar₁ 1) w‖ ≤ 1 := by sorry
end LL_BoxSides1201
