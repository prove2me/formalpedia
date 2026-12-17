-- Prove2me | Theorems.hex_48.hex_28.Thm_BorgersOpenQuestion_claim_ud_inf_largest
-- name    : BorgersOpenQuestion.claim_ud_inf_largest
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T22:04:03.116926+00:00
-- url     : https://prove2.me/theorems/48280c00-9a3a-5c0b-8c57-f6c698fe8b59
-- title:
--   Claim, p. 14 — UD∞ is the largest set with the non-domination property
-- statement:
--   Claim (unnumbered, Section 5.1.2, p. 14): for a stochastic mechanism $M=\langle S,g\rangle$ with finite strategy sets (finite agents $I$, $|I|\ge2$, finite outcomes $Z$, $|Z|\ge2$) and any cardinal state $u$, $UD^\infty(M,u)=\times_i\bigcap_{k\ge1}UD^k_i(M,u)$ is the largest set that satisfies the non-domination property: it satisfies the property, and every product set $\times_j\tilde S_j$ that satisfies it is contained in $UD^\infty(M,u)$.
--
--   Differences from the source:
--   - encoding: stochastic mechanism with finite strategy sets S_i (footnote 1) → strategy types S : I → Type u with ∀ i, Finite (S i), u an arbitrary universe; reason: Lean convention; every finite strategy set is in bijection with such a type
--   - encoding: cardinal state u^θ → any u : I → Z → ℝ; reason: every such profile is a cardinal representation of the ordinal state it induces, so these are exactly the cardinal states ∪_{θ∈Θ*} Ω[θ, ℝ]
--   - encoding: "the largest set that satisfies the non-domination property" → two conjuncts: UD∞ satisfies it, and every product set satisfying it is a subset of UD∞; reason: this is what "largest" means for sets ordered by inclusion
--   - encoding: opponent profiles s_{-i} ∈ S̃_{-i} → full profiles s with the i-th coordinate overwritten by Function.update; reason: Lean convention; the overwritten coordinate is irrelevant, so the same opponent profiles are quantified
--   - encoding: lotteries Δ(Z) → points of stdSimplex ℝ Z; reason: Lean convention; same probability vectors and same expected utilities
-- source:
--   Xiong, Börgers’s Open Question Resolved, arXiv:2509.20790v1, Section 5.1.2 (unnumbered claim), p. 14

import Mathlib
import Definitions.hex_31.hex_87.Def_BorgersOpenQuestion_Model
import Definitions.hex_3e.hex_50.Def_BorgersOpenQuestion_Dominance
import Definitions.hex_f9.hex_14.Def_BorgersOpenQuestion_NonDomination

universe u

namespace BorgersOpenQuestion

/-- **Claim, p. 14** (Xiong, *Börgers’s Open Question Resolved*, arXiv:2509.20790v1, Section 5.1.2,
p. 14, unnumbered). "It is straightforward to show that `UD∞(M, u^θ)` is the largest set that
satisfies the non-domination property."

**Formalization Note.**
* Standing assumptions (p. 4): `I`, `Z` finite, `|I| ≥ 2`, `|Z| ≥ 2`. The claim sits in Section 5,
  where mechanisms have finite strategy sets (footnote 1, p. 5): `S : I → Type u` with
  `∀ i, Finite (S i)` (Section 6, p. 18, notes that infinite mechanisms need transfinite deletion).
* The cardinal state `u : I → Z → ℝ` is arbitrary: every such profile is a cardinal representation
  of the ordinal state it induces, so this is every `u^θ ∈ ∪_{θ∈Θ*} Ω[θ, ℝ]`.
* "Largest set that satisfies the property" is stated as two conjuncts: `UD∞(M, u)` (its factors
  `⋂_{k ≥ 1} UD^k_i(M, u)`) satisfies the non-domination property, and every product set
  `×_j T j` satisfying it is contained in `UD∞(M, u)`. -/
theorem claim_ud_inf_largest {I Z : Type*} [Fintype I] [DecidableEq I] [Fintype Z] [DecidableEq Z]
    (hI : 2 ≤ Fintype.card I) (hZ : 2 ≤ Fintype.card Z)
    {S : I → Type u} (hS : ∀ i, Finite (S i)) (g : ((i : I) → S i) → Lottery Z)
    (u : I → Z → ℝ) :
    HasNonDominationProperty g u (fun i => ⋂ k : ℕ, udk g u (k + 1) i) ∧
      ∀ T : (i : I) → Set (S i), HasNonDominationProperty g u T →
        Set.pi Set.univ T ⊆ UDInf g u := by sorry

end BorgersOpenQuestion
