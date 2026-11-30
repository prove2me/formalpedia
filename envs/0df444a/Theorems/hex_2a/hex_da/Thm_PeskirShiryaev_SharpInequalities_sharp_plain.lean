-- Prove2me | Theorems.hex_2a.hex_da.Thm_PeskirShiryaev_SharpInequalities_sharp_plain
-- name    : PeskirShiryaev.SharpInequalities.sharp_plain
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T02:11:21.527032+00:00
-- url     : https://prove2.me/theorems/2adaef4f-323e-579d-b26d-e2639a5e7b1a
-- title:
--   Sharpness of the L log L maximal inequality for submartingales
-- statement:
--   Fix $x\ge0$ and $c>1$, and let $G(y)=y\log y$. There is a nonnegative càdlàg uniformly integrable submartingale $Z$ started at $x$, on the canonical path space with some probability measure and filtration, with almost sure terminal limit $L$, such that $\mathbb E\,G(L)<\infty$ and
--
--   $$\mathbb E\sup_{t>0}Z_t=W_{\log}(x;c)+c\,\mathbb E\,G(L),\qquad W_{\log}(x;c)=\begin{cases}\dfrac{c^2}{e(c-1)},&0\le x\le v_*,\\[1mm] cx\log\dfrac{c}{x(c-1)},&x>v_*,\end{cases}$$
--
--   with $v_*=c/(e(c-1))$. Thus the constant (19.2.28) in Corollary 19.6 cannot be improved.
-- source:
--   Peskir and Shiryaev, Optimal Stopping and Free-Boundary Problems (Birkhäuser 2006), https://doi.org/10.1007/978-3-7643-7390-0, Section 19.2, printed pp. 274-282, Corollary 19.2 eq. (19.2.28) and Corollary 19.6 (sharpness)

import Definitions.hex_1f.hex_4c.Def_PeskirShiryaev_SharpInequalities_submartingaleSetting
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

namespace PeskirShiryaev.SharpInequalities

theorem sharp_plain (x c : ℝ) (hx : 0 ≤ x) (hc : 1 < c) : SharpAt LogCost.plain x c := by sorry

end PeskirShiryaev.SharpInequalities
