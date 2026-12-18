-- Prove2me | Theorems.hex_3f.hex_23.Thm_UnstructuredDemand_local_ulln
-- name    : UnstructuredDemand.local_ulln
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T05:00:44.361892+00:00
-- url     : https://prove2.me/theorems/3f23a3c4-ad30-5e32-963f-913bb633b0d9
-- title:
--   Local uniform law of large numbers near a point
-- statement:
--   **Local uniform law of large numbers.** Let $\xi_0,\xi_1,\dots$ be independent and identically distributed random elements of a measurable space $\mathcal X$, defined on a probability space $(\Omega,\mathcal F,\mathbb P)$. Let $N\subseteq\mathbb R^d$ be open, let $\gamma_0\in N$, and let $\Phi:\mathbb R^d\times\mathcal X\to\mathbb R$ satisfy:
--
--   1. $x\mapsto\Phi(g,x)$ is measurable for every $g\in N$;
--   2. for every $i$, almost surely $g\mapsto\Phi(g,\xi_i)$ is continuous on $N$;
--   3. there is an integrable random variable $D$ such that almost surely $|\Phi(g,\xi_0)|\le D$ for all $g\in N$.
--
--   Then for every $\eta>0$ there is $\delta>0$ such that, with probability tending to one as $n\to\infty$,
--
--   $$
--   \sup_{\|g-\gamma_0\|<\delta}\Big|\frac1n\sum_{i=0}^{n-1}\Phi(g,\xi_i)-\mathbb E\,\Phi(\gamma_0,\xi_0)\Big|\le\eta .
--   $$
--
--   This is the standard device behind consistency of plug-in estimators evaluated at a consistent preliminary estimator $\hat\gamma\to_p\gamma_0$. Examples are sample Hessians and information matrices $\frac1n\sum_i\Phi(\hat\gamma,\xi_i)$, as in the claim $\hat H\to_p H$ in the proofs of Propositions 5 and 7.
--
--   **Formalization Note** "With probability tending to one" is the mission's `WithProbabilityOne`: the outer probability of the failure event tends to $0$. The norm on $\mathbb R^d$ is Mathlib's sup norm, but the ball size $\delta$ is existential, so the choice of norm is immaterial.
-- source:
--   arXiv:2601.05374v2 (From Unstructured Data to Demand Counterfactuals), proofs of Propositions 5 and 7, pp. 52-53 (PDF 53-54): consistency Ĥ →p H of sample information matrices evaluated at γ̂ →p γ0 (standard uniform-LLN argument, cf. Newey & McFadden 1994, Lemma 4.3).

import Definitions.hex_6f.hex_22.Def_UnstructuredDemand_Asymptotics

set_option autoImplicit false

open Filter MeasureTheory ProbabilityTheory Topology

namespace UnstructuredDemand

theorem local_ulln
    {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X] {d : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ξ : ℕ → Ω → X) (hξ : ∀ i, Measurable (ξ i)) (hind : iIndepFun ξ μ)
    (hid : ∀ i, IdentDistrib (ξ i) (ξ 0) μ μ)
    (N : Set (Vec d)) (hN : IsOpen N) (γ0 : Vec d) (hγ0 : γ0 ∈ N)
    (Φ : Vec d → X → ℝ) (hΦ : ∀ g ∈ N, Measurable (Φ g))
    (D : Ω → ℝ) (hD : Integrable D μ)
    (hcont : ∀ i, ∀ᵐ ω ∂μ, ContinuousOn (fun g => Φ g (ξ i ω)) N)
    (hbound : ∀ᵐ ω ∂μ, ∀ g ∈ N, |Φ g (ξ 0 ω)| ≤ D ω) :
    ∀ η > 0, ∃ δ > 0, WithProbabilityOne μ (fun n ω => ∀ g, ‖g - γ0‖ < δ →
      |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, Φ g (ξ i ω) - ∫ ω, Φ γ0 (ξ 0 ω) ∂μ| ≤ η) := by sorry

end UnstructuredDemand
