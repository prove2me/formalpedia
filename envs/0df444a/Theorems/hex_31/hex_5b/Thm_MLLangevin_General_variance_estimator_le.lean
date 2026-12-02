-- Prove2me | Theorems.hex_31.hex_5b.Thm_MLLangevin_General_variance_estimator_le
-- name    : MLLangevin.General.variance_estimator_le
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T06:52:53.95656+00:00
-- url     : https://prove2.me/theorems/315b5f78-79bd-5f8b-afeb-b86a3d5f1a21
-- title:
--   Variance of the multilevel occupation estimator with explicit constant (Proposition 3.3, $\tau\ge0$)
-- statement:
--   Let $(B^{(r)})_{r\ge0}$ be independent standard $d$-dimensional Brownian motions on $(\Omega,\mathcal F,\mathbb P)$. Let $b$, $\sigma$ and $f:\mathbb R^d\to\mathbb R$ be Lipschitz, and let $\bar X^{\gamma,x_0}$ be the Euler scheme with step $\gamma$ started at $x_0$. Assume that $(\mathbf H_1)$, $(\mathbf H_2)$ and $(\mathbf H_4)$ hold for every driving motion $B^{(r)}$, with constants $\alpha>0$, $\eta_0\le\frac12$, $c_1(\cdot)$, $c_2$, $c_4$ and $\mathfrak a\in[1,2]$. Let $\gamma_0\in(0,\eta_0]$ with $\alpha\gamma_0\le1$, and set $\gamma_r=\gamma_02^{-r}$. Let $R\in\mathbb N$ and $T_0>0$, set $T_r=T_02^{-\frac{1+\mathfrak a}2r}$, and let $\tau\ge0$ with $2\tau\le T_R$. Then the multilevel estimator $\mathcal Y=\mathcal Y(R,(\gamma_r)_r,\tau,(T_r)_r,x_0,f)$ of (7) is square integrable and
--
--   $$\operatorname{Var}(\mathcal Y)\le 10^4\,\frac{[f]_1^2}{\alpha T_0}\Big(c_4^2+\max(c_2^2,c_2c_4)\,\gamma_0^{\mathfrak a}\log(\gamma_0^{-1})\,\big((\mathfrak a-1)^{-2}\wedge R^2\big)\Big),$$
--
--   where $(\mathfrak a-1)^{-2}\wedge R^2$ is read as $R^2$ when $\mathfrak a=1$.
--
--   This is Proposition 3.3 of Egéa–Panloup with the universal constant $c_u$ made explicit ($c_u=10^4$), the warm start allowed to vanish ($\tau\ge0$), and any $R\in\mathbb N$ allowed. Together with the bias bound, it gives the mean-squared error of Proposition 3.1.
--
--   **Formalization Note.** $\operatorname{Var}$ is Mathlib's real-valued `variance`, $[f]_1$ is `lipConst f`, $T_r$ is `geomHorizon T₀ 𝔞 r`, and $(\mathfrak a-1)^{-2}\wedge R^2$ is `minTerm 𝔞 R`. The independence hypothesis is `iIndepFun` of the path-valued maps $\omega\mapsto B^{(r)}(\cdot,\omega)$.
-- source:
--   Egéa–Panloup, Multilevel-Multistep Langevin pathwise average for Gibbs approximation, arXiv:2109.07753v2, pp. 23–26: variance decomposition (32) and Proposition 3.3 with its proof (universal constant c_u made explicit).

import Mathlib
import Definitions.hex_2c.hex_de.Def_MLLangevin_General_Setting

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace MLLangevin.General

theorem variance_estimator_le {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (B : ℕ → ℝ≥0 → Ω → Rd d)
    (hB : ∀ r, EthierKurtz.IsStandardBrownian P (B r))
    (hind : iIndepFun (fun r ω => fun t => B r t ω) P)
    (b : Rd d → Rd d) (σ : Rd d → (Rd d →L[ℝ] Rd d))
    (hb : ∃ K, LipschitzWith K b) (hσ : ∃ K, LipschitzWith K σ)
    (f : Rd d → ℝ) (hf : ∃ K, LipschitzWith K f) (πγ : ℝ → Measure (Rd d))
    (α 𝔞 η₀ : ℝ) (x₀ : Rd d) (c₁ : Rd d → ℝ) (c₂ c₄ : ℝ)
    (hα : 0 < α) (h𝔞 : 1 ≤ 𝔞 ∧ 𝔞 ≤ 2) (hη₀ : η₀ ≤ 1 / 2)
    (hH1 : ∀ r, H1 P b σ (B r) f πγ α η₀ c₁) (hH2 : ∀ r, H2 P b σ (B r) x₀ η₀ 𝔞 c₂)
    (hH4 : ∀ r, H4 P b σ (B r) x₀ η₀ c₁ c₄)
    (γ₀ : ℝ) (hγ₀ : 0 < γ₀ ∧ γ₀ ≤ η₀) (hαγ : α * γ₀ ≤ 1) (R : ℕ) (τ T₀ : ℝ) (hτ : 0 ≤ τ)
    (hT₀ : 0 < T₀) (hτR : 2 * τ ≤ geomHorizon T₀ 𝔞 R) :
    MemLp (estimator b σ x₀ γ₀ R τ (geomHorizon T₀ 𝔞) B f) 2 P ∧
      variance (estimator b σ x₀ γ₀ R τ (geomHorizon T₀ 𝔞) B f) P
        ≤ 10000 * lipConst f ^ 2 / (α * T₀)
          * (c₄ ^ 2 + max (c₂ ^ 2) (c₂ * c₄) * γ₀ ^ 𝔞 * Real.log γ₀⁻¹ * minTerm 𝔞 R) := by sorry

end MLLangevin.General
