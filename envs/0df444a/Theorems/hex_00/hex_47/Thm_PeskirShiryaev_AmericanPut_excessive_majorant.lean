-- Prove2me | Theorems.hex_00.hex_47.Thm_PeskirShiryaev_AmericanPut_excessive_majorant
-- name    : PeskirShiryaev.AmericanPut.excessive_majorant
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T01:04:17.042428+00:00
-- url     : https://prove2.me/theorems/0047f11d-e962-4994-bb69-1d54a519148a
-- title:
--   Excessive majorants dominate the American put value
-- statement:
--   Throughout, $B$ is the model's standard Brownian motion (continuous paths, natural filtration $(\mathcal F_s)_{s\ge0}$), $r,\sigma,K,T>0$, $\gamma=r-\sigma^2/2$, $X^x_s=x\exp(\sigma B_s+\gamma s)$ is the geometric Brownian stock, $G(x)=(K-x)^+$ is the put payoff, and $V(t,x)=\sup_{0\le\tau\le T-t}E[e^{-r\tau}G(X^x_\tau)]$ is the stopping value (supremum over stopping times of the natural filtration). Let $F:\mathbb R\times\mathbb R\to\mathbb R$ be bounded, with $x\mapsto F(t,x)$ measurable for each $t$, such that for all $t\in[0,T]$ and $x>0$: $F(t,x)\ge G(x)$, and $E[e^{-rh}F(t+h,X^x_h)]\le F(t,x)$ for $0\le h\le T-t$. Then
--
--   $$V(t,x)\le F(t,x)\qquad (t\in[0,T],\ x>0).$$
--
--   This is the minimality of the value among excessive majorants of the gain (Chapter I, Theorem 2.4 of the source).
-- source:
--   Goran Peskir and Albert N. Shiryaev, Optimal Stopping and Free-Boundary Problems, Birkhäuser 2006, https://doi.org/10.1007/978-3-7643-7390-0, Chapter I Theorem 2.4 (smallest superharmonic majorant), pp. 37-44

import Definitions.hex_93.hex_ab.Def_PeskirShiryaev_AmericanPut_Premium

open MeasureTheory ProbabilityTheory

open scoped NNReal ENNReal

namespace PeskirShiryaev.AmericanPut

theorem excessive_majorant {Ω : Type*} [MeasurableSpace Ω] (M : Model Ω)
    (F : ℝ → ℝ → ℝ) (hFm : ∀ t, Measurable (F t)) (C : ℝ) (hFC : ∀ t x, |F t x| ≤ C)
    (hFG : ∀ t ∈ Set.Icc 0 M.T, ∀ x : ℝ, 0 < x → M.payoff x ≤ F t x)
    (hexc : ∀ t ∈ Set.Icc 0 M.T, ∀ x : ℝ, 0 < x → ∀ h : ℝ≥0, (h : ℝ) ≤ M.T - t →
      ∫ ω, Real.exp (-M.r * h) * F (t + h) (M.stock x h ω) ∂M.P ≤ F t x) :
    ∀ t ∈ Set.Icc 0 M.T, ∀ x : ℝ, 0 < x → M.value t x ≤ F t x := by sorry

end PeskirShiryaev.AmericanPut
