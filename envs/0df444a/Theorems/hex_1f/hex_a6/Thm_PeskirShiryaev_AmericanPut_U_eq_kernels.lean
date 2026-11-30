-- Prove2me | Theorems.hex_1f.hex_a6.Thm_PeskirShiryaev_AmericanPut_U_eq_kernels
-- name    : PeskirShiryaev.AmericanPut.U_eq_kernels
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T01:04:26.51942+00:00
-- url     : https://prove2.me/theorems/1fa6b307-77cc-5224-8698-d65a9ae4c119
-- title:
--   Gaussian-kernel form of $U^c$
-- statement:
--   Throughout, $B$ is the model's standard Brownian motion (continuous paths, natural filtration $(\mathcal F_s)_{s\ge0}$), $r,\sigma,K,T>0$, $\gamma=r-\sigma^2/2$, $X^x_s=x\exp(\sigma B_s+\gamma s)$ is the geometric Brownian stock, $G(x)=(K-x)^+$ is the put payoff, and $V(t,x)=\sup_{0\le\tau\le T-t}E[e^{-r\tau}G(X^x_\tau)]$ is the stopping value (supremum over stopping times of the natural filtration). For any $c:\mathbb R\to\mathbb R$, $t\le T$ and $x\ge0$,
--
--   $$U^c(t,x)=e^{-r(T-t)}\int_0^K F(T-t,x,K-z)\,dz+rK\int_0^{T-t}e^{-ru}F\big(u,x,c(t+u)\big)\,du,$$
--
--   where $F$ is the transition kernel `transitionCDF`. The right side is `european t x + premium c t x`; this is the passage from (25.2.38) to (25.2.39) (and from (25.2.40) to (25.2.41)-(25.2.42)).
-- source:
--   Goran Peskir and Albert N. Shiryaev, Optimal Stopping and Free-Boundary Problems, Birkhäuser 2006, https://doi.org/10.1007/978-3-7643-7390-0, Section 25.2, (25.2.38)-(25.2.42), p. 386

import Definitions.hex_93.hex_ab.Def_PeskirShiryaev_AmericanPut_Premium

open MeasureTheory ProbabilityTheory

open scoped NNReal ENNReal

namespace PeskirShiryaev.AmericanPut

theorem U_eq_kernels {Ω : Type*} [MeasurableSpace Ω] (M : Model Ω) (c : ℝ → ℝ) (t x : ℝ)
    (ht : t ≤ M.T) (hx : 0 ≤ x) :
    M.U c t x = M.european t x + M.premium c t x := by sorry

end PeskirShiryaev.AmericanPut
