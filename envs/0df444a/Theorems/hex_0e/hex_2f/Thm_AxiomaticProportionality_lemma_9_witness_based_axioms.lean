-- Prove2me | Theorems.hex_0e.hex_2f.Thm_AxiomaticProportionality_lemma_9_witness_based_axioms
-- name    : AxiomaticProportionality.lemma_9_witness_based_axioms
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:37:10.552487+00:00
-- url     : https://prove2.me/theorems/0e2f9c18-ec21-5d27-b2d8-d4ff73353feb
-- title:
--   Lemma 9 — witness-based notions satisfy independence of losers; cohesiveness-based ones also robustness to fully satisfied voters
-- statement:
--   Let $w$ be a witness function of $f$. Then $f$ satisfies independence of losers. If $(f,w)$ is cohesiveness-based, then $f$ also satisfies robustness to fully satisfied voters.
--
--   Differences from the source:
--   - encoding: instances I = (N, A, C, k) with N = [n] (n ∈ ℕ⁺), a finite candidate set C, ballots A_i ⊆ C, k ∈ ℕ⁺ and m ≥ k; restrictions I|C′ for |C′| ≥ k → Instance with voters Fin n (0 < n), candidates a Finset ℕ, A i ⊆ C, 0 < k ≤ |C|; a ProportionalityNotion bundles f(I) ⊆ (C choose k); I.restrict C′ h takes the proof h : k ≤ |C′| as a quantified hypothesis; reason: every finite candidate set is in bijection with a finite set of naturals and every renaming is expressible, so the instance class is the same up to relabelling; the size proof always exists where it is quantified
--   - encoding: witness function w(I, W) ⊆ 2^N ∖ {∅} for committees W; local embeddings by a bijection Φ_N : N′ → N̂′ and an injection Φ_C on W ∪ ⋃_{N′} A_i → WitnessFn defined on all Finset ℕ with (i), (ii) and ∅ ∉ w(I, W) imposed at committees; Φ_N, Φ_C total maps with Set.BijOn / Set.InjOn / Set.MapsTo on the relevant sets; reason: values at non-committees are never used; every partial map extends to a total one (voter types are non-empty, ℕ is infinite)
--   - encoding: (f, w) cohesiveness-based / satisfying individual discontentment / merge-proofness, for a witness function w of f → CohesivenessBased f w, IndividualDiscontentment f w and MergeProofness f w each include IsWitnessFunction f w; reason: Definitions 12–14 are stated for "a proportionality notion f with witness function w"
-- source:
--   Dong, Peters, An Axiomatic Analysis of Proportionality Notions in Approval-Based Multiwinner Voting, arXiv:2605.04612v1, Lemma 9, printed p. 15 (PDF p. 16); proof printed pp. 22–23

import Mathlib
import Definitions.hex_a6.hex_c0.Def_AxiomaticProportionality_Axioms
import Definitions.hex_e6.hex_ed.Def_AxiomaticProportionality_Witness

namespace AxiomaticProportionality

/-- **Lemma 9** (arXiv:2605.04612v1, printed p. 15, PDF p. 16; proof printed pp. 22–23). If `w` is a
witness function of `f`, then `f` satisfies independence of losers; if moreover `(f, w)` is
cohesiveness-based, `f` also satisfies robustness to fully satisfied voters. -/
theorem lemma_9_witness_based_axioms (f : ProportionalityNotion) (w : WitnessFn)
    (hw : IsWitnessFunction f w) :
    IndependenceOfLosers f ∧ (CohesivenessBased f w → RobustnessToFullySatisfied f) := by sorry

end AxiomaticProportionality
