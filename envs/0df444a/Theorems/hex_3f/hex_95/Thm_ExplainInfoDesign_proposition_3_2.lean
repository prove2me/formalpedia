-- Prove2me | Theorems.hex_3f.hex_95.Thm_ExplainInfoDesign_proposition_3_2
-- name    : ExplainInfoDesign.proposition_3_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:35:07.493117+00:00
-- url     : https://prove2.me/theorems/3f95c042-a6f2-5ee2-a0a9-7993163b859f
-- title:
--   Proposition 3.2 — uniform prior and binary-valued u: PoE = 2/3 for every K ≥ 4
-- statement:
--   **Proposition 3.2.** Let $\mathcal C_{\mathrm{unif,bin}}$ be the class of instances $\mathcal I=(F,u)$ with $F=\mathrm{Uniform}[0,1]$ and binary-valued $u$ ($u(x)\in\{0,1\}$). Then, for any $K\ge4$, $\mathrm{PoE}(\mathcal C_{\mathrm{unif,bin}},K)=\frac23$.
--
--   Formally: every binary-valued upper semicontinuous $u$ has $\mathrm{OPT}^{\mathrm{part}}_{\mathcal I}(K)\ge\frac23\mathrm{OPT}_{\mathcal I}(K)$, and some such $u$ (Example 2.2) has $\mathrm{OPT}_{\mathcal I}(K)>0$ and $\mathrm{OPT}^{\mathrm{part}}_{\mathcal I}(K)\le\frac23\mathrm{OPT}_{\mathcal I}(K)$. (Appendix A.1 swaps "lower" and "upper" bound and writes "PoE(I,K) ≤ 2/3" in Case 1 where ≥ is meant; these are typos in the proof, not in the statement.)
--
--   Differences from the source:
--   - encoding: information policy (S, π) with |S| ≤ K → Scheme on the signal type Fin K; reason: any finite S with |S| ≤ K embeds into Fin K; unused signals are sent with probability 0
--   - encoding: PoE as the ratio OPT^·_I(K)/OPT_I(K) and its infimum over the class → a multiplicative bound for every instance of the class plus matching instances with OPT_I(K) > 0; reason: OPT_I(K) can be 0 (u = 0 at every attainable posterior mean); no division by zero
--   - encoding: OPT as a max → real supremum (iSup) over the policies of the class; reason: the values lie in [0, 1], the class is nonempty; attainment is Lemma 4.1 / Corollary 4.1
--   - encoding: binary-valued u → u u.s.c. with values in {0, 1} on [0, 1]; reason: upper semicontinuity is the standing assumption on every interim utility (p. 7)
-- source:
--   Chen, Lin, Tang and Tucker-Foltz, Explainable Information Design, arXiv:2508.14196v4, Proposition 3.2, p. 12 (PDF 13); proof in Appendix A.1

import Mathlib
import Definitions.hex_22.hex_66.Def_ExplainInfoDesign_IntervalPartitional
open MeasureTheory Set

namespace ExplainInfoDesign

/-- **Proposition 3.2** (arXiv:2508.14196v4, p. 12; proof in Appendix A.1). Let `C_unif,bin` be the
class of instances `I = (F, u)` with `F = Uniform[0, 1]` and binary-valued `u` (`u(x) ∈ {0, 1}`).
Then for every `K ≥ 4`, `PoE(C_unif,bin, K) = 2/3`.

**Formalization Note.** The infimum is stated as a lower bound for every instance of the class
(`OPT^part_I(K) ≥ (2/3) OPT_I(K)`) together with an instance of the class with
`OPT_I(K) > 0` attaining `OPT^part_I(K) ≤ (2/3) OPT_I(K)` (Example 2.2). Binary-valued `u` is
also upper semicontinuous (standing assumption). -/
theorem proposition_3_2 (K : ℕ) (hK : 4 ≤ K) :
    (∀ u : ℝ → ℝ, IsUtility stateInterval u → IsBinary stateInterval u →
        (2 / 3 : ℝ) * OPT unifUnit u K ≤ OPTpart unifUnit u K) ∧
    (∃ u : ℝ → ℝ, IsUtility stateInterval u ∧ IsBinary stateInterval u ∧ 0 < OPT unifUnit u K ∧
        OPTpart unifUnit u K ≤ (2 / 3 : ℝ) * OPT unifUnit u K) := by sorry

end ExplainInfoDesign
