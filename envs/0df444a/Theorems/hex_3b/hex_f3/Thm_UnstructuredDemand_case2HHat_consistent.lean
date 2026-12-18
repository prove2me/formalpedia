-- Prove2me | Theorems.hex_3b.hex_f3.Thm_UnstructuredDemand_case2HHat_consistent
-- name    : UnstructuredDemand.case2HHat_consistent
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T05:24:38.435188+00:00
-- url     : https://prove2.me/theorems/3bf3dcbb-aae4-5e0a-9b50-3f8d5f0b847c
-- title:
--   Case 2: $\hat H \to_p H$ at a consistent $\hat\gamma$
-- statement:
--   **Consistency of the sample information matrix in Case 2.** In the individual-level discrete-choice model of Case 2, individuals $i=0,1,\dots$ are i.i.d.; individual $i$ has observed state $x_i$, choice vector $d_i\in\{0,1\}^{J+1}$, and model choice probabilities $\sigma_i(\gamma)=(\sigma_{i0}(\gamma),\dots,\sigma_{iJ}(\gamma))$ with the outside option last. Write $\dot\sigma_i(\gamma)$ for the $J\times d_\gamma$ Jacobian of the inside probabilities and $V_i(\gamma)=\operatorname{diag}(\sigma_i^{\mathrm{in}}(\gamma))-\sigma_i^{\mathrm{in}}(\gamma)\sigma_i^{\mathrm{in}}(\gamma)'$ for the covariance of the inside choices. Define
--
--   $$
--   \hat H=\frac1n\sum_{i=1}^n \dot\sigma_i(\hat\gamma)'V_i(\hat\gamma)^{-1}\dot\sigma_i(\hat\gamma),\qquad H=\mathbb E\big[\dot\sigma_i(\gamma_0)'V_i(\gamma_0)^{-1}\dot\sigma_i(\gamma_0)\big].
--   $$
--
--   Under Assumption 3 of the paper, if $\hat\gamma=\gamma_0+o_p(1)$, then
--
--   $$
--   \hat H\to_p H,
--   $$
--
--   that is, every entry of $\hat H-H$ is $o_p(1)$.
--
--   This is the step "$\hat H\to_p H$ by the proof of Proposition 5" used at the start of the proof of Proposition 7, and it also enters the score expansion of Lemma 2.
--
--   **Formalization Note** $\hat H$ and $H$ are the mission's `case2HHat` and `case2H`; the hypothesis $\hat\gamma-\gamma_0=o_p(1)$ is `StochLittleO` with rate $1$, and the conclusion is the coordinatewise `StochLittleOMatrix`.
-- source:
--   arXiv:2601.05374v2 (From Unstructured Data to Demand Counterfactuals), proof of Proposition 7, p. 53 (PDF 54): 'Ĥ →p H by the proof of Proposition 5'; see also proof of Proposition 5, pp. 51-52, and Lemma 2 proof (Newey & McFadden 1994, Lemma 2.4/4.3).

import Definitions.hex_b6.hex_a0.Def_UnstructuredDemand_Case2

set_option autoImplicit false

open Filter MeasureTheory

namespace UnstructuredDemand

theorem case2HHat_consistent
    {Ω : Type*} [MeasurableSpace Ω] (dγ J dθ de dObs : ℕ)
    (E : Case2Experiment Ω dγ J dθ de dObs) (μ : Measure Ω)
    [IsProbabilityMeasure μ]
    (hA3 : Case2Assumption3 E μ)
    (hγ : StochLittleO μ (fun n w ↦ E.γHat n w - E.γ0) (fun _ ↦ 1)) :
    StochLittleOMatrix μ (fun n w ↦ case2HHat E n w - case2H E μ) (fun _ ↦ 1) := by sorry

end UnstructuredDemand
