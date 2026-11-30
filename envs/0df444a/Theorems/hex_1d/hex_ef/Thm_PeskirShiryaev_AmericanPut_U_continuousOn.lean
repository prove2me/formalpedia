-- Prove2me | Theorems.hex_1d.hex_ef.Thm_PeskirShiryaev_AmericanPut_U_continuousOn
-- name    : PeskirShiryaev.AmericanPut.U_continuousOn
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T01:05:28.44717+00:00
-- url     : https://prove2.me/theorems/1def1fab-d03f-4c54-86fe-345253f9a5a3
-- title:
--   Continuity of the early-exercise-premium functional $U^c$
-- statement:
--   Throughout, $B$ is the model's standard Brownian motion (continuous paths, natural filtration $(\mathcal F_s)_{s\ge0}$), $r,\sigma,K,T>0$, $\gamma=r-\sigma^2/2$, $X^x_s=x\exp(\sigma B_s+\gamma s)$ is the geometric Brownian stock, $G(x)=(K-x)^+$ is the put payoff, and $V(t,x)=\sup_{0\le\tau\le T-t}E[e^{-r\tau}G(X^x_\tau)]$ is the stopping value (supremum over stopping times of the natural filtration). For a function $c:\mathbb R\to\mathbb R$ let
--
--   $$U^c(t,x)=e^{-r(T-t)}E\,G(X^x_{T-t})+rK\int_0^{T-t}e^{-ru}P\big(X^x_u\le c(t+u)\big)\,du .$$
--
--   If $c$ is measurable and continuous outside a countable set, then $(t,x)\mapsto U^c(t,x)$ is continuous on $[0,T]\times(0,\infty)$. This is the function (25.2.40) of the uniqueness proof.
-- source:
--   Goran Peskir and Albert N. Shiryaev, Optimal Stopping and Free-Boundary Problems, Birkhäuser 2006, https://doi.org/10.1007/978-3-7643-7390-0, Section 25.2, (25.2.40)-(25.2.42), p. 386

import Definitions.hex_93.hex_ab.Def_PeskirShiryaev_AmericanPut_Premium

open MeasureTheory ProbabilityTheory

open scoped NNReal ENNReal

namespace PeskirShiryaev.AmericanPut

theorem U_continuousOn {Ω : Type*} [MeasurableSpace Ω] (M : Model Ω) (c : ℝ → ℝ)
    (hc : Measurable c) (hcc : Set.Countable {s | ¬ ContinuousAt c s}) :
    ContinuousOn (fun p : ℝ × ℝ => M.U c p.1 p.2) (Set.Icc 0 M.T ×ˢ Set.Ioi 0) := by sorry

end PeskirShiryaev.AmericanPut
