-- Prove2me | Theorems.hex_1b.hex_d5.Thm_PeskirShiryaev_SharpInequalities_sharp_plus
-- name    : PeskirShiryaev.SharpInequalities.sharp_plus
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T02:11:19.351948+00:00
-- url     : https://prove2.me/theorems/1bd5f7bb-9765-4839-a284-3ea04bf445f2
-- title:
--   Sharpness of the L log+ L maximal inequality for submartingales
-- statement:
--   Fix $x\ge0$ and $c>1$, and let $G(y)=y\log^+y$. There is a nonnegative càdlàg uniformly integrable submartingale $Z$ started at $x$, on the canonical path space with some probability measure and filtration, with almost sure terminal limit $L$, such that $\mathbb E\,G(L)<\infty$ and
--
--   $$\mathbb E\sup_{t>0}Z_t=W_{+}(x;c)+c\,\mathbb E\,G(L),$$
--
--   where $W_+(x;c)$ is the three-branch constant (19.2.45): $u_*=1+1/(e^c(c-1))$ for $0\le x\le u_*$, $x+(1-x)\log(x-1)-(c+\log(c-1))(x-1)$ for $u_*<x\le s_*=c/(c-1)$, and $cx\log\frac{c}{x(c-1)}$ for $x>s_*$. Thus the constant in Corollary 19.6 for the positive-logarithm cost cannot be improved.
-- source:
--   Peskir and Shiryaev, Optimal Stopping and Free-Boundary Problems (Birkhäuser 2006), https://doi.org/10.1007/978-3-7643-7390-0, Section 19.2, printed pp. 274-282, Corollary 19.4 eq. (19.2.45) and Corollary 19.6 (sharpness)

import Definitions.hex_1f.hex_4c.Def_PeskirShiryaev_SharpInequalities_submartingaleSetting
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

namespace PeskirShiryaev.SharpInequalities

theorem sharp_plus (x c : ℝ) (hx : 0 ≤ x) (hc : 1 < c) : SharpAt LogCost.plus x c := by sorry

end PeskirShiryaev.SharpInequalities
