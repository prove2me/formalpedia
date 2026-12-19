-- Prove2me | Theorems.hex_31.hex_79.Thm_UnstructuredDemand_S_stable_of_charFun
-- name    : UnstructuredDemand.S.stable_of_charFun
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T15:37:01.240677+00:00
-- url     : https://prove2.me/theorems/3179a937-24e8-5a30-be94-063fa3fbf7f5
-- title:
--   Conditional characteristic functions determine an $\mathcal M$-stable mixed Gaussian limit
-- statement:
--   Let $(\Omega,\mathcal F,\mu)$ be a probability space and let $\mathcal M\subseteq\mathcal F$ be a sub-$\sigma$-algebra. Let $G\sim N(0,1)$ be independent of $\mathcal M$, let $v\ge 0$ be $\mathcal M$-measurable, and let $X_1,X_2,\dots$ be a.e.-measurable real random variables. Suppose that for every $A\in\mathcal M$ and every $t\in\mathbb R$,
--
--   $$
--   \int_A e^{\,i t X_n}\,d\mu \;\longrightarrow\; \int_A e^{-v t^2/2}\,d\mu \qquad (n\to\infty).
--   $$
--
--   Then, with $Z=\sqrt{v}\,G$:
--
--   1. $X_n\to Z$ $\mathcal M$-stably: for every continuity point $z$ of $y\mapsto\mu(Z\le y)$ and every $A\in\mathcal M$, $\mu(A\cap\{X_n\le z\})\to\mu(A\cap\{Z\le z\})$;
--   2. $Z$ is a centered mixed Gaussian with $\mathcal M$-measurable variance $v$: for all $A\in\mathcal M$ and $t\in\mathbb R$, $\int_A\cos(tZ)\,d\mu=\int_A e^{-vt^2/2}\,d\mu$ and $\int_A\sin(tZ)\,d\mu=0$.
--
--   This is the "characteristic functions on $\mathcal M$-events" criterion for stable convergence. It is used to identify the limit of the bias-corrected estimator in Proposition 1 once the conditional characteristic functions of its linear term have been computed.
--
--   **Formalization Note** Stable convergence and the mixed-Gaussian property are the platform predicates `StableInDistribution_v2` and `IsZeroMeanMixedGaussian_v2`.
-- source:
--   Stable convergence criterion, cf. Häusler and Luschgy (2015), Stable Convergence and Stable Limit Theorems, Ch. 3; Used in place of Theorem 2 of Hahn, Kuersteiner and Mazzocco (2022) in the proof of Proposition 1 of Hong et al., From Unstructured Data to Demand Counterfactuals: Theory and Practice, arXiv:2601.05374v2, pp. 45-47 (PDF 46-48), where the limit of the market/micro linear term is identified as M-stable mixed Gaussian.

import Definitions.hex_f2.hex_c2.Def_UnstructuredDemand_Asymptotics_v2

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology

namespace UnstructuredDemand.S

theorem stable_of_charFun {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (G : Ω → ℝ) (hG : Measurable G) (hGlaw : μ.map G = gaussianReal 0 1)
    (X : ℕ → Ω → ℝ) (hX : ∀ n, AEMeasurable (X n) μ)
    (ℳ : MeasurableSpace Ω) (hℳ : ℳ ≤ mΩ)
    (hGind : Indep ℳ (MeasurableSpace.comap G inferInstance) μ)
    (v : Ω → ℝ) (hv : Measurable[ℳ] v) (hv0 : ∀ w, 0 ≤ v w)
    (hcf : ∀ A : Set Ω, MeasurableSet[ℳ] A → ∀ t : ℝ,
      Tendsto (fun n => ∫ w in A, Complex.exp (((t * X n w : ℝ) : ℂ) * Complex.I) ∂μ) atTop
        (𝓝 (∫ w in A, ((Real.exp (-(v w * t ^ 2) / 2) : ℝ) : ℂ) ∂μ))) :
    StableInDistribution_v2 μ ℳ X (fun w => Real.sqrt (v w) * G w) ∧
      IsZeroMeanMixedGaussian_v2 μ ℳ (fun w => Real.sqrt (v w) * G w) v := by sorry

end UnstructuredDemand.S
