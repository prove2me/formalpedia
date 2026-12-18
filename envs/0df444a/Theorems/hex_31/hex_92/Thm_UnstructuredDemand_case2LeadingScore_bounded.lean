-- Prove2me | Theorems.hex_31.hex_92.Thm_UnstructuredDemand_case2LeadingScore_bounded
-- name    : UnstructuredDemand.case2LeadingScore_bounded
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T05:31:36.577479+00:00
-- url     : https://prove2.me/theorems/3192c736-2583-5a47-9e94-279afe0c9729
-- title:
--   Case 2: the leading score $Z_n$ is $O_p(1)$
-- statement:
--   **The leading score of Case 2 is bounded in probability.** In the individual-level discrete-choice model of Case 2, consider the leading term of the score at the true parameter $\gamma_0$:
--
--   $$
--   Z_n=\frac{1}{\sqrt n}\sum_{i=1}^n \dot\sigma_i(\gamma_0)'V_i(\gamma_0)^{-1}\big(d_i-\sigma_i(\gamma_0)\big).
--   $$
--
--   Here $d_i$ is the vector of inside choice indicators of individual $i$, $\sigma_i(\gamma_0)$ the vector of inside choice probabilities, $\dot\sigma_i$ its Jacobian, and $V_i=\operatorname{diag}(\sigma_i)-\sigma_i\sigma_i'$.
--
--   Under Assumption 3 of the paper, $Z_n=O_p(1)$. Concretely: for every deterministic sequence $C_n\to\infty$,
--
--   $$
--   \Pr\big(\|Z_n\|\le C_n\big)\to 1 .
--   $$
--
--   Lemma 2 of the paper shows $Z_n\to_d N(0,H)$, which implies this tightness. The bound is the form in which $Z_n$ enters the proof of Proposition 7, where the deviation $\sqrt{\mathrm{LM}_1}-\|A\sqrt n(\hat e-e^*)\|$ is shown to be $O_p(1)$.
--
--   **Formalization Note** $Z_n$ is the mission's `case2LeadingScore`, and "with probability tending to one" is `WithProbabilityOne`. The quantifier over all $C_n\to\infty$ is the standard sequential characterization of $O_p(1)$.
-- source:
--   arXiv:2601.05374v2 (From Unstructured Data to Demand Counterfactuals), Lemma 2 and its proof, p. 52-53 (PDF 53-54): Z_n := n^{-1/2} Σ σ̇_i(γ0)'V_i(γ0)^{-1}(d_i − σ_i(γ0)) →d N(0,H), used as Z_n = O_p(1) in the proof of Proposition 7, p. 53-54.

import Definitions.hex_b6.hex_a0.Def_UnstructuredDemand_Case2

set_option autoImplicit false

open Filter MeasureTheory

namespace UnstructuredDemand

theorem case2LeadingScore_bounded
    {Ω : Type*} [MeasurableSpace Ω] (dγ J dθ de dObs : ℕ)
    (E : Case2Experiment Ω dγ J dθ de dObs) (μ : Measure Ω)
    [IsProbabilityMeasure μ]
    (hA3 : Case2Assumption3 E μ)
    (C : ℕ → ℝ) (hC : Tendsto C atTop atTop) :
    WithProbabilityOne μ (fun n w ↦ ‖case2LeadingScore E n w‖ ≤ C n) := by sorry

end UnstructuredDemand
