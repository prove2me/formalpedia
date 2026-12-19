-- Prove2me | Theorems.hex_22.hex_4e.Thm_UnstructuredDemand_C1_market_charFun
-- name    : UnstructuredDemand.C1.market_charFun
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T15:48:51.957126+00:00
-- url     : https://prove2.me/theorems/224e3d4d-f6a4-5663-9001-b283dab6118c
-- title:
--   Case 1: the market part of the linear term is asymptotically independent Gaussian
-- statement:
--   Under Assumption 1, let $c$ be $\mathcal M$-measurable and write
--   $$L^A_n(c)=\frac{1}{\sqrt n}\sum_{i=1}^n\big(k_i(\gamma_0)-\kappa_0-c'm_i(\gamma_0)\big),\qquad \sigma^2_A(c)=\operatorname{Var}(k_1(\gamma_0))+c'Vc-2c'K .$$
--   Let $\mathcal G=\mathcal M\vee\sigma(\text{micro observations})$. Then for every $t\in\mathbb R$ and every sequence $\Psi_n$ of $\mathcal G$-measurable complex random variables with $|\Psi_n|\le1$,
--
--   $$
--   \mathbb E\big[\Psi_n\,e^{\,itL^A_n(c)}\big]-\mathbb E\big[\Psi_n\,e^{-t^2\sigma^2_A(c)/2}\big]\longrightarrow 0 .
--   $$
--
--   In words, the market part is asymptotically a centered Gaussian with conditional variance $\sigma_A^2(c)$, independent of the microdata and of $\mathcal M$. This is the market component of the joint $\mathcal M$-stable convergence of $T_{1,T}$ in the proof of Proposition 1. It rests on the independence of the markets $t>\tau$ from $\mathcal G$ and on the i.i.d. central limit theorem.
--
--   **Formalization Note** $L^A_n$ and $\sigma^2_A$ are `marketLin` and `marketVar` from the definition `UnstructuredDemand_Case1Lin`.
-- source:
--   Hong et al., From Unstructured Data to Demand Counterfactuals, arXiv:2601.05374v2, proof of Proposition 1, p. 46 (PDF 47): joint M-stable limit (Z_A, Z_M) of the market and micro parts of T_{1,T}, market component

import Definitions.hex_bb.hex_7c.Def_UnstructuredDemand_Case1Lin

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology

namespace UnstructuredDemand.C1

theorem market_charFun {Ω : Type*} [mΩ : MeasurableSpace Ω] {dγ dz dm dMarket τ : ℕ}
    (E : Case1Experiment Ω dγ dz dm dMarket τ) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (hA1 : Case1Assumption1 E μ)
    (c : Ω → Vec dz) (hc : Measurable[E.conditioning] c) (t : ℝ)
    (Ψ : ℕ → Ω → ℂ)
    (hΨ : ∀ n, Measurable[E.conditioning ⊔
      ⨆ p : Fin τ × ℕ, MeasurableSpace.comap (E.microObs p.1 p.2) inferInstance] (Ψ n))
    (hΨb : ∀ n w, ‖Ψ n w‖ ≤ 1) :
    Tendsto (fun n => (∫ w, Ψ n w * Complex.exp (((t * marketLin E μ c n w : ℝ) : ℂ) * Complex.I) ∂μ) -
        ∫ w, Ψ n w * ((Real.exp (-(t ^ 2 * marketVar E μ (c w)) / 2) : ℝ) : ℂ) ∂μ)
      atTop (𝓝 0) := by sorry

end UnstructuredDemand.C1
