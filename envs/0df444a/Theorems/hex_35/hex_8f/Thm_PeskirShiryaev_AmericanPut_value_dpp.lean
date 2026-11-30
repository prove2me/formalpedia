-- Prove2me | Theorems.hex_35.hex_8f.Thm_PeskirShiryaev_AmericanPut_value_dpp
-- name    : PeskirShiryaev.AmericanPut.value_dpp
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T01:04:22.911407+00:00
-- url     : https://prove2.me/theorems/358f19ec-5f33-4d36-8cb7-ce4aade509ae
-- title:
--   Dynamic programming inequality for the American put value
-- statement:
--   Throughout, $B$ is the model's standard Brownian motion (continuous paths, natural filtration $(\mathcal F_s)_{s\ge0}$), $r,\sigma,K,T>0$, $\gamma=r-\sigma^2/2$, $X^x_s=x\exp(\sigma B_s+\gamma s)$ is the geometric Brownian stock, $G(x)=(K-x)^+$ is the put payoff, and $V(t,x)=\sup_{0\le\tau\le T-t}E[e^{-r\tau}G(X^x_\tau)]$ is the stopping value (supremum over stopping times of the natural filtration). For $t\in[0,T]$, $x>0$ and $0\le h\le T-t$,
--
--   $$E\big[e^{-rh}\,V(t+h,X^x_h)\big]\le V(t,x).$$
--
--   Equivalently $s\mapsto e^{-rs}V(t+s,X^x_s)$ is a supermartingale. This is the excessivity of the value function, part of the general theory recalled in Section 25.2 ("it is possible to apply Corollary 2.9 (Finite horizon) with Remark 2.10").
-- source:
--   Goran Peskir and Albert N. Shiryaev, Optimal Stopping and Free-Boundary Problems, Birkhäuser 2006, https://doi.org/10.1007/978-3-7643-7390-0, Chapter I Theorem 2.4 / Corollary 2.9, applied in Section 25.2 paragraph 2(i), p. 379

import Definitions.hex_93.hex_ab.Def_PeskirShiryaev_AmericanPut_Premium

open MeasureTheory ProbabilityTheory

open scoped NNReal ENNReal

namespace PeskirShiryaev.AmericanPut

theorem value_dpp {Ω : Type*} [MeasurableSpace Ω] (M : Model Ω) (t x : ℝ)
    (ht : t ∈ Set.Icc 0 M.T) (hx : 0 < x) (h : ℝ≥0) (hh : (h : ℝ) ≤ M.T - t) :
    ∫ ω, Real.exp (-M.r * h) * M.value (t + h) (M.stock x h ω) ∂M.P ≤ M.value t x := by sorry

end PeskirShiryaev.AmericanPut
