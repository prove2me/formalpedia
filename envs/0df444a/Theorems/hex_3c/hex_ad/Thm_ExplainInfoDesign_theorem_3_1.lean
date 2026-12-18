-- Prove2me | Theorems.hex_3c.hex_ad.Thm_ExplainInfoDesign_theorem_3_1
-- name    : ExplainInfoDesign.theorem_3_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:34:33.082676+00:00
-- url     : https://prove2.me/theorems/3cadbdc9-d321-532e-9a1e-5ab66093fcb9
-- title:
--   Theorem 3.1 — single-dimensional price of explainability is exactly 1/2
-- statement:
--   **Theorem 3.1** (PoE for general utility functions). In the $(m=1)$-dimensional case:
--   * PoE lower bound: for any instance $\mathcal I=(F,u)$ and any $K\ge2$, $\mathrm{PoE}(\mathcal I,K)\ge1/2$;
--   * PoE upper bound: for any $\varepsilon>0$ there is an instance $\mathcal I=(F,u)$ such that, for any $K\ge2$, $\mathrm{PoE}(\mathcal I,K)\le1/2+\varepsilon$.
--
--   As a result, for the class $\mathcal C_{\mathrm{all}}$ of all instances with continuous $F$ and arbitrary $u$, $\mathrm{PoE}(\mathcal C_{\mathrm{all}},K)=\inf_{\mathcal I}\mathrm{OPT}^{\mathrm{part}}_{\mathcal I}(K)/\mathrm{OPT}_{\mathcal I}(K)=\frac12$.
--
--   Instances have a prior on $[0,1]$ that is absolutely continuous with full support and an upper semicontinuous $u:[0,1]\to[0,1]$ (Section 2). Formally: $\mathrm{OPT}_{\mathcal I}(K)\le2\,\mathrm{OPT}^{\mathrm{part}}_{\mathcal I}(K)$ for every instance and $K\ge2$; for every $\varepsilon>0$ one instance has, for every $K\ge2$, $\mathrm{OPT}_{\mathcal I}(K)>0$ and $\mathrm{OPT}^{\mathrm{part}}_{\mathcal I}(K)\le(\frac12+\varepsilon)\mathrm{OPT}_{\mathcal I}(K)$.
--
--   Differences from the source:
--   - encoding: information policy (S, π) with |S| ≤ K → Scheme on the signal type Fin K; reason: any finite S with |S| ≤ K embeds into Fin K; unused signals are sent with probability 0
--   - encoding: PoE as the ratio OPT^·_I(K)/OPT_I(K) and its infimum over the class → a multiplicative bound for every instance of the class plus matching instances with OPT_I(K) > 0; reason: OPT_I(K) can be 0 (u = 0 at every attainable posterior mean); no division by zero
--   - encoding: OPT as a max → real supremum (iSup) over the policies of the class; reason: the values lie in [0, 1], the class is nonempty; attainment is Lemma 4.1 / Corollary 4.1
-- source:
--   Chen, Lin, Tang and Tucker-Foltz, Explainable Information Design, arXiv:2508.14196v4, Theorem 3.1, p. 11 (PDF 12)

import Mathlib
import Definitions.hex_22.hex_66.Def_ExplainInfoDesign_IntervalPartitional
open MeasureTheory Set

namespace ExplainInfoDesign

/-- **Theorem 3.1** (PoE for general utility functions; arXiv:2508.14196v4, p. 11). In the
single-dimensional case (`m = 1`, state space `[0, 1]`):
* lower bound: for every instance `I = (F, u)` and every `K ≥ 2`, `PoE(I, K) ≥ 1/2`;
* upper bound: for every `ε > 0` there is one instance `I = (F, u)` with `PoE(I, K) ≤ 1/2 + ε`
  for every `K ≥ 2`.
Hence `PoE(C_all, K) = inf_{I ∈ C_all} OPT^part_I(K) / OPT_I(K) = 1/2`.

**Formalization Note.** Ratios are stated multiplicatively (`OPT_I(K)` may be `0`); the
upper-bound instance has `OPT_I(K) > 0` for every `K ≥ 2`. Instances are continuous priors
(absolutely continuous, full support on `[0, 1]`) with u.s.c. `u : [0, 1] → [0, 1]`. -/
theorem theorem_3_1 :
    (∀ (F : Measure ℝ) (u : ℝ → ℝ), IsContinuousPrior stateInterval F →
        IsUtility stateInterval u → ∀ K : ℕ, 2 ≤ K → OPT F u K ≤ 2 * OPTpart F u K) ∧
    (∀ ε : ℝ, 0 < ε → ∃ (F : Measure ℝ) (u : ℝ → ℝ), IsContinuousPrior stateInterval F ∧
        IsUtility stateInterval u ∧ ∀ K : ℕ, 2 ≤ K →
          0 < OPT F u K ∧ OPTpart F u K ≤ (1 / 2 + ε) * OPT F u K) := by sorry

end ExplainInfoDesign
