-- Prove2me | Theorems.hex_42.hex_db.Thm_AxiomaticProportionality_proposition_39_priceability_profile
-- name    : AxiomaticProportionality.proposition_39_priceability_profile
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:39:42.717099+00:00
-- url     : https://prove2.me/theorems/42db5746-4481-5eeb-b4dc-54539445145d
-- title:
--   Proposition 39 — axiomatic profile of priceability
-- statement:
--   Priceability is witness-based and satisfies independence of losers, monotonicity and lower quota for party-lists. It is not a lower quota extension, and it satisfies neither robustness to fully satisfied voters nor independence of approval swaps. No witness function for priceability satisfies individual discontentment, none satisfies merge-proofness, and none is cohesiveness-based.
--
--   Differences from the source:
--   - encoding: instances I = (N, A, C, k) with N = [n] (n ∈ ℕ⁺), a finite candidate set C, ballots A_i ⊆ C, k ∈ ℕ⁺ and m ≥ k; restrictions I|C′ for |C′| ≥ k → Instance with voters Fin n (0 < n), candidates a Finset ℕ, A i ⊆ C, 0 < k ≤ |C|; a ProportionalityNotion bundles f(I) ⊆ (C choose k); I.restrict C′ h takes the proof h : k ≤ |C′| as a quantified hypothesis; reason: every finite candidate set is in bijection with a finite set of naturals and every renaming is expressible, so the instance class is the same up to relabelling; the size proof always exists where it is quantified
--   - encoding: LQ(I): |W ∩ C_x| ≥ min(⌊k n_x/n⌋, |C_x|) for every party C_x → for every voter i: min(k·|{j : A_j = A_i}| / n, |A_i|) ≤ |W ∩ A_i| (floor division in ℕ); reason: a party without voters imposes min(0, ·) = 0 and every party with voters is the ballot of each of its voters; LQ(I) is the same set on party-list instances
--   - encoding: witness function w(I, W) ⊆ 2^N ∖ {∅} for committees W; local embeddings by a bijection Φ_N : N′ → N̂′ and an injection Φ_C on W ∪ ⋃_{N′} A_i → WitnessFn defined on all Finset ℕ with (i), (ii) and ∅ ∉ w(I, W) imposed at committees; Φ_N, Φ_C total maps with Set.BijOn / Set.InjOn / Set.MapsTo on the relevant sets; reason: values at non-committees are never used; every partial map extends to a total one (voter types are non-empty, ℕ is infinite)
--   - encoding: (f, w) cohesiveness-based / satisfying individual discontentment / merge-proofness, for a witness function w of f → CohesivenessBased f w, IndividualDiscontentment f w and MergeProofness f w each include IsWitnessFunction f w; reason: Definitions 12–14 are stated for "a proportionality notion f with witness function w"
--   - encoding: p : N × C → [0, 1], budget B > 0 → p : Fin n → ℕ → ℝ with 0 ≤ p i c ≤ 1 for c ∈ C, B : ℝ with 0 < B; sums over C; reason: values outside C are never used
-- source:
--   Dong, Peters, An Axiomatic Analysis of Proportionality Notions in Approval-Based Multiwinner Voting, arXiv:2605.04612v1, Proposition 39, printed p. 42 (PDF p. 43); proof printed pp. 43–44

import Mathlib
import Definitions.hex_a8.hex_80.Def_AxiomaticProportionality_PartyList
import Definitions.hex_a6.hex_c0.Def_AxiomaticProportionality_Axioms
import Definitions.hex_ca.hex_19.Def_AxiomaticProportionality_FullNotions

namespace AxiomaticProportionality

/-- **Proposition 39** (arXiv:2605.04612v1, printed p. 42, PDF p. 43; proof printed pp. 43–44).
Priceability is a witness-based proportionality notion satisfying independence of losers,
monotonicity and lower quota for party-lists. It is not a lower quota extension and satisfies
neither robustness to fully satisfied voters nor independence of approval swaps. No witness
function for priceability satisfies individual discontentment, merge-proofness or
cohesiveness-basedness. -/
theorem proposition_39_priceability_profile :
    WitnessBased Priceability ∧ IndependenceOfLosers Priceability ∧ Monotonicity Priceability ∧
      LowerQuota Priceability ∧ ¬LowerQuotaExtension Priceability ∧
      ¬RobustnessToFullySatisfied Priceability ∧ ¬IndependenceOfApprovalSwaps Priceability ∧
      (¬∃ w : WitnessFn, IndividualDiscontentment Priceability w) ∧
      (¬∃ w : WitnessFn, MergeProofness Priceability w) ∧
      (¬∃ w : WitnessFn, CohesivenessBased Priceability w) := by sorry

end AxiomaticProportionality
