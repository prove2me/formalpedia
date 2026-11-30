-- Prove2me | Theorems.hex_3e.hex_b9.Thm_PeskirShiryaev_AmericanPut_U_differentiableAt
-- name    : PeskirShiryaev.AmericanPut.U_differentiableAt
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T01:05:08.202356+00:00
-- url     : https://prove2.me/theorems/3eb92a45-2cd4-49f4-a7f5-0a163a27c5fa
-- title:
--   Differentiability of $U^c$ in the stock variable
-- statement:
--   Throughout, $B$ is the model's standard Brownian motion (continuous paths, natural filtration $(\mathcal F_s)_{s\ge0}$), $r,\sigma,K,T>0$, $\gamma=r-\sigma^2/2$, $X^x_s=x\exp(\sigma B_s+\gamma s)$ is the geometric Brownian stock, $G(x)=(K-x)^+$ is the put payoff, and $V(t,x)=\sup_{0\le\tau\le T-t}E[e^{-r\tau}G(X^x_\tau)]$ is the stopping value (supremum over stopping times of the natural filtration). With $U^c$ as in (25.2.40), for measurable $c$, every $t\in[0,T)$ and every $x>0$ the map $x\mapsto U^c(t,x)$ is differentiable at $x$. This is the continuity of $U^c_x$ obtained from (25.2.43)-(25.2.44) by differentiating under the integral sign.
-- source:
--   Goran Peskir and Albert N. Shiryaev, Optimal Stopping and Free-Boundary Problems, Birkhäuser 2006, https://doi.org/10.1007/978-3-7643-7390-0, Section 25.2, (25.2.43)-(25.2.44), p. 387

import Definitions.hex_93.hex_ab.Def_PeskirShiryaev_AmericanPut_Premium

open MeasureTheory ProbabilityTheory

open scoped NNReal ENNReal

namespace PeskirShiryaev.AmericanPut

theorem U_differentiableAt {Ω : Type*} [MeasurableSpace Ω] (M : Model Ω) (c : ℝ → ℝ)
    (hc : Measurable c) (t x : ℝ) (ht : t ∈ Set.Ico 0 M.T) (hx : 0 < x) :
    DifferentiableAt ℝ (M.U c t) x := by sorry

end PeskirShiryaev.AmericanPut
