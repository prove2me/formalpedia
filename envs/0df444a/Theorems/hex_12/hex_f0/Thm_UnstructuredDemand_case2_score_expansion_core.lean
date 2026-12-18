-- Prove2me | Theorems.hex_12.hex_f0.Thm_UnstructuredDemand_case2_score_expansion_core
-- name    : UnstructuredDemand.case2_score_expansion_core
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T05:41:32.973885+00:00
-- url     : https://prove2.me/theorems/12f07469-eb53-5e67-8d7e-fec7063d7962
-- title:
--   Lemma 2 (expansion): $\sqrt n\hat S=Z_n+o_p(1)-(H+o_p(1))\sqrt n(\hat\gamma-\gamma_0)$
-- statement:
--   **Score expansion for individual choice data (Lemma 2, expansion part).** In the individual-level discrete-choice model of Case 2, let $\hat S$ be the sample score of the multinomial log-likelihood evaluated at an estimator $\hat\gamma$:
--
--   $$
--   \hat S=\frac1n\sum_{i=1}^n\sum_{j=0}^J\frac{d_{ij}}{\sigma_{ij}(\hat\gamma)}\,\dot\sigma_{ij}(\hat\gamma).
--   $$
--
--   Let $Z_n=n^{-1/2}\sum_i\dot\sigma_i(\gamma_0)'V_i(\gamma_0)^{-1}(d_i-\sigma_i(\gamma_0))$ be the leading score, and let $H=\mathbb E[\dot\sigma_i(\gamma_0)'V_i(\gamma_0)^{-1}\dot\sigma_i(\gamma_0)]$.
--
--   Under Assumption 3 of the paper, if $\hat\gamma=\gamma_0+o_p(1)$, then
--
--   $$
--   \sqrt n\,\hat S=Z_n+o_p(1)-\big(H+o_p(1)\big)\,\sqrt n(\hat\gamma-\gamma_0).
--   $$
--
--   Precisely: there are a random vector sequence $r_n=o_p(1)$ and a random matrix sequence $R_n=o_p(1)$ such that, for every $n$ and every sample point, $\sqrt n\,\hat S=Z_n+r_n-(H+R_n)\sqrt n(\hat\gamma-\gamma_0)$.
--
--   This is the expansion half of Lemma 2. The other half, $Z_n\to_d N(0,H)$, is not included. The expansion is the input to the proofs of Propositions 6 and 7, which relate the LM statistic to the parameter error.
--
--   **Formalization Note** $\hat S$, $Z_n$ and $H$ are the mission's `case2Score`, `case2LeadingScore` and `case2H`. The $o_p(1)$ terms are `StochLittleO` with rate $1$ (coordinatewise for the matrix).
-- source:
--   arXiv:2601.05374v2 (From Unstructured Data to Demand Counterfactuals), Lemma 2, p. 52 (PDF 53), first display (the expansion), with its proof on pp. 52-53 (PDF 53-54); the Gaussian limit of Z_n is omitted.

import Definitions.hex_b6.hex_a0.Def_UnstructuredDemand_Case2

set_option autoImplicit false

open Filter MeasureTheory

namespace UnstructuredDemand

theorem case2_score_expansion_core
    {Ω : Type*} [MeasurableSpace Ω] (dγ J dθ de dObs : ℕ)
    (E : Case2Experiment Ω dγ J dθ de dObs) (μ : Measure Ω)
    [IsProbabilityMeasure μ]
    (hA3 : Case2Assumption3 E μ)
    (hγ : StochLittleO μ (fun n w ↦ E.γHat n w - E.γ0) (fun _ ↦ 1)) :
    ∃ (r : ℕ → Ω → Vec dγ) (R : ℕ → Ω → Mat dγ dγ),
      StochLittleO μ r (fun _ ↦ 1) ∧ StochLittleOMatrix μ R (fun _ ↦ 1) ∧
      ∀ (n : ℕ) w,
        (Real.sqrt n) • case2Score E n w = case2LeadingScore E n w + r n w -
          Matrix.mulVec (case2H E μ + R n w)
            ((Real.sqrt n) • (E.γHat n w - E.γ0)) := by sorry

end UnstructuredDemand
