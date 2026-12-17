-- Prove2me | Theorems.hex_2b.hex_c9.Thm_PrivPrivSPA_theorem_3_2
-- name    : PrivPrivSPA.theorem_3_2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T21:25:45.620869+00:00
-- url     : https://prove2.me/theorems/2bc96024-7ae7-5266-90aa-690fddcd8e7d
-- title:
--   Theorem 3.2 (corrected: strict = strictly worse for deviations on a positive-probability set of signals) — a strict efficient equilibrium with revenue ≥ WEL̄ − ε, private private
-- statement:
--   Assume $\max_iv_i$ is nondegenerate. For every $\varepsilon>0$ there are a private private information structure $I$ and a strict equilibrium $\sigma$ that is efficient and has $\mathrm{Rev}(I,\sigma)\ge\overline{\mathrm{WEL}}-\varepsilon$.
--
--   Differences from the source:
--   - encoding: N bidders → bidders Fin N with hypothesis 2 ≤ N; reason: secmax of a single bid is undefined; the proofs work with N ≥ 2 ("for N ≥ 2", p. 47)
--   - reading: common discrete value space V ⊆ [0,1], v̄ = max V, prior λ ∈ Δ(V^N), symmetric → V countable (finite or countably infinite) with greatest element vbar, λ a PMF on Fin N → ℝ supported in V^N and invariant under permutations of coordinates (SymPrior); reason: "discrete" is read as countable; restricting to finite V would be a special case
--   - encoding: measurable signal spaces S_i; strategies measurable maps S_i → Δ(B), B = [0, v̄] → S : Fin N → Type with MeasurableSpace instances; strategies Markov kernels S_i → ℝ carried by [0, vbar] after every signal; reason: Lean convention; every measurable signal space (in Type) and every mixed strategy is covered
--   - encoding: bid restriction (p. 9): after any signal the bid is supported on [0, highest valuation in the posterior], i.e. never an amount sure to exceed the value → for almost every own signal s_i, bids b with posterior probability P(v_i ≥ b | s_i) = 0 get probability 0 (BidRestricted, posterior = conditional kernel of (s_i, v_i)); reason: the posterior is defined up to null sets of signals; "sure to be strictly greater than her value" is exactly posterior probability 0 of v_i ≥ b
--   - reading: Section 3 standing assumption, stated once (p. 9): max_i v_i nondegenerate → hypothesis hP : P.MaxNondegenerate (max v not constant on supp λ); reason: the section restricts to this case and footnote 11 says exact extraction fails otherwise
--   - correction: strict equilibrium: all inequalities of Definition 2.1 strict → strict inequality for every admissible deviation that differs from σ_i on a set of signals of positive probability (IsStrictBNE); reason: literally unsatisfiable (σ†_i = σ_i or a null-set change gives equality); footnote 10 ("unique best response") and the proof of Lemma 3.7 (pp. 45–48, every bid b ≠ s_i strictly worse) support the repair
-- source:
--   Liu, Tang, Wang and Zhang, Private Private Information in Second-Price Auction, arXiv:2604.24530v2, Theorem 3.2, p. 10

import Mathlib
import Definitions.hex_06.hex_50.Def_PrivPrivSPA_Conditions

open MeasureTheory ProbabilityTheory

namespace PrivPrivSPA

/-- Liu, Tang, Wang and Zhang, *Private Private Information in Second-Price Auction*, arXiv:2604.24530v2, Theorem 3.2, p. 10.

Approximate full surplus extraction with a strict efficient equilibrium (Theorem 3.2). For
every `ε > 0` there are a private private information structure and a strict equilibrium that
is efficient with `Rev(I,σ) ≥ WEL̄ − ε`.

**Formalization Note.** "Strict" is `IsStrictBNE`: strict inequality against every admissible
deviation that differs from `σ_i` on a set of signals of positive probability (the literal
"all inequalities strict" is unsatisfiable: `σ†_i = σ_i`). Section 3's standing nondegeneracy of
`max_i v_i` (p. 9) is a hypothesis; `N ≥ 2`. -/
theorem theorem_3_2 {N : ℕ} (hN : 2 ≤ N) (P : SymPrior N) (hP : P.MaxNondegenerate)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (S : Fin N → Type) (_ : ∀ i, MeasurableSpace (S i)) (I : InfoStructure P S)
      (σ : (i : Fin N) → MixedStrategy (S i)),
      I.IsPrivatePrivate ∧ I.IsStrictBNE σ ∧ I.IsEfficient σ ∧
        P.welMax - ε ≤ I.revenue σ := by sorry

end PrivPrivSPA
