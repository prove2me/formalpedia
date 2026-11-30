-- Prove2me | Theorems.hex_19.hex_de.Thm_PeskirShiryaev_AmericanPut_optional_sampling_super
-- name    : PeskirShiryaev.AmericanPut.optional_sampling_super
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T01:04:38.588+00:00
-- url     : https://prove2.me/theorems/19de2e4c-4eca-4f60-9f92-edb53094a952
-- title:
--   Optional sampling for bounded continuous supermartingales
-- statement:
--   Throughout, $B$ is the model's standard Brownian motion (continuous paths, natural filtration $(\mathcal F_s)_{s\ge0}$), $r,\sigma,K,T>0$, $\gamma=r-\sigma^2/2$, $X^x_s=x\exp(\sigma B_s+\gamma s)$ is the geometric Brownian stock, $G(x)=(K-x)^+$ is the put payoff, and $V(t,x)=\sup_{0\le\tau\le T-t}E[e^{-r\tau}G(X^x_\tau)]$ is the stopping value (supremum over stopping times of the natural filtration). A random time $\tau\ge0$ is called *optional* when $\{\tau<s\}\in\mathcal F_s$ for every $s\ge0$; every stopping time is optional. Let $(Y_s)_{s\ge0}$ be a uniformly bounded real process whose paths are continuous on $[0,T_0]$, with $Y_s$ $\mathcal F_s$-measurable for $s\le T_0$, and with the supermartingale property $\int_A Y_{s'}\,dP\le\int_A Y_s\,dP$ for $A\in\mathcal F_s$ and $s\le s'\le T_0$. If $\sigma\le\tau\le T_0$ are optional times, then
--
--   $$E[Y_\tau]\le E[Y_\sigma].$$
--
--   This is the supermartingale form of the optional sampling theorem, used in the Snell-envelope arguments behind the existence of optimal stopping times (Chapter I, Theorem 2.4 and Corollary 2.9 of the source).
-- source:
--   Goran Peskir and Albert N. Shiryaev, Optimal Stopping and Free-Boundary Problems, Birkhäuser 2006, https://doi.org/10.1007/978-3-7643-7390-0, optional sampling theorem p. 60; Chapter I Theorem 2.4 / Corollary 2.9 (pp. 37-49)

import Definitions.hex_93.hex_ab.Def_PeskirShiryaev_AmericanPut_Premium

open MeasureTheory ProbabilityTheory

open scoped NNReal ENNReal

namespace PeskirShiryaev.AmericanPut

theorem optional_sampling_super {Ω : Type*} [MeasurableSpace Ω] (M : Model Ω)
    (Y : ℝ≥0 → Ω → ℝ) (T0 : ℝ≥0) (C : ℝ)
    (hcont : ∀ ω, ContinuousOn (fun s => Y s ω) (Set.Iic T0))
    (hadapt : ∀ s, s ≤ T0 → Measurable[M.filtration s] (Y s))
    (hbdd : ∀ s ω, |Y s ω| ≤ C)
    (hsuper : ∀ s s', s ≤ s' → s' ≤ T0 → ∀ A, MeasurableSet[M.filtration s] A →
      ∫ ω in A, Y s' ω ∂M.P ≤ ∫ ω in A, Y s ω ∂M.P)
    (σ τ : Ω → ℝ≥0) (hστ : ∀ ω, σ ω ≤ τ ω) (hτ : ∀ ω, τ ω ≤ T0)
    (hσo : ∀ s : ℝ≥0, MeasurableSet[M.filtration s] {ω | σ ω < s})
    (hτo : ∀ s : ℝ≥0, MeasurableSet[M.filtration s] {ω | τ ω < s}) :
    ∫ ω, Y (τ ω) ω ∂M.P ≤ ∫ ω, Y (σ ω) ω ∂M.P := by sorry

end PeskirShiryaev.AmericanPut
