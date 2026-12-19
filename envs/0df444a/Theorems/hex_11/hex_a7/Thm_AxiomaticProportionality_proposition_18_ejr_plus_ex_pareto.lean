-- Prove2me | Theorems.hex_11.hex_a7.Thm_AxiomaticProportionality_proposition_18_ejr_plus_ex_pareto
-- name    : AxiomaticProportionality.proposition_18_ejr_plus_ex_pareto
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:39:00.738678+00:00
-- url     : https://prove2.me/theorems/11a7221c-ce2a-5c5f-8fa8-bcd5aa8ed1e4
-- title:
--   Proposition 18 — EJR+ ∩ exPareto satisfies all axioms of Corollary 11 except cohesiveness-basedness (corrected: external Pareto optimality over sets of at most k candidates)
-- statement:
--   With external Pareto optimality meaning that no set $W'$ of at most $k$ candidates, disjoint from $W$, makes every voter strictly better off:
--   - $\mathrm{EJR+}\cap\mathrm{exPareto}$ with its natural witness is witness-based: the natural witness is a witness function;
--   - it satisfies individual discontentment;
--   - it is a lower quota extension;
--   - it satisfies monotonicity and independence of approval swaps;
--   - no cohesiveness-based witness function for $\mathrm{EJR+}\cap\mathrm{exPareto}$ exists.
--
--   Differences from the source:
--   - encoding: instances I = (N, A, C, k) with N = [n] (n ∈ ℕ⁺), a finite candidate set C, ballots A_i ⊆ C, k ∈ ℕ⁺ and m ≥ k; restrictions I|C′ for |C′| ≥ k → Instance with voters Fin n (0 < n), candidates a Finset ℕ, A i ⊆ C, 0 < k ≤ |C|; a ProportionalityNotion bundles f(I) ⊆ (C choose k); I.restrict C′ h takes the proof h : k ≤ |C′| as a quantified hypothesis; reason: every finite candidate set is in bijection with a finite set of naturals and every renaming is expressible, so the instance class is the same up to relabelling; the size proof always exists where it is quantified
--   - encoding: rational thresholds |N′| ≥ ℓn/k, |N′| ≥ |T|n/k, |N′| > ℓn/(k+1) → ℓ·n ≤ k·|N′|, |T|·n ≤ k·|N′|, ℓ·n < (k+1)·|N′| in ℕ; reason: k > 0, so cross-multiplication is an equivalence
--   - encoding: LQ(I): |W ∩ C_x| ≥ min(⌊k n_x/n⌋, |C_x|) for every party C_x → for every voter i: min(k·|{j : A_j = A_i}| / n, |A_i|) ≤ |W ∩ A_i| (floor division in ℕ); reason: a party without voters imposes min(0, ·) = 0 and every party with voters is the ballot of each of its voters; LQ(I) is the same set on party-list instances
--   - encoding: witness function w(I, W) ⊆ 2^N ∖ {∅} for committees W; local embeddings by a bijection Φ_N : N′ → N̂′ and an injection Φ_C on W ∪ ⋃_{N′} A_i → WitnessFn defined on all Finset ℕ with (i), (ii) and ∅ ∉ w(I, W) imposed at committees; Φ_N, Φ_C total maps with Set.BijOn / Set.InjOn / Set.MapsTo on the relevant sets; reason: values at non-committees are never used; every partial map extends to a total one (voter types are non-empty, ℕ is infinite)
--   - encoding: (f, w) cohesiveness-based / satisfying individual discontentment / merge-proofness, for a witness function w of f → CohesivenessBased f w, IndividualDiscontentment f w and MergeProofness f w each include IsWitnessFunction f w; reason: Definitions 12–14 are stated for "a proportionality notion f with witness function w"
--   - correction: external Pareto optimality: no other committee W′ (|W′| = k) with W ∩ W′ = ∅ and |A_i ∩ W| < |A_i ∩ W′| for every voter; with this reading Proposition 18's first clause (witness-based) is false → ExPareto quantifies over sets W′ ⊆ C with |W′| ≤ k (disjoint from W, every voter strictly better); reason: counterexample to the printed reading (DISPROOF.md): n = 12, k = 4, C = {w1..w4, a, b, c, d}, W = {w1..w4}, ballots {w1,w2,a,b,c} ×3, {w1,a,b}, {w1,a,c}, {w1,b,c}, {a} ×2, {b} ×2, {c} ×2; W satisfies EJR+, is dominated by {a,b,c,d}, but after deleting the unapproved d it is externally Pareto optimal, so EJR+ ∩ exPareto violates independence of unapproved candidates and is not witness-based (Proposition 29). With |W′| ≤ k the natural witness transports along local embeddings, and lower quota extension still holds because Σ_x (⌊k n_x/n⌋ + 1) > k; Figure 6 is unaffected. Excluded cases: none (the notion changes, the claim is kept whole)
-- source:
--   Dong, Peters, An Axiomatic Analysis of Proportionality Notions in Approval-Based Multiwinner Voting, arXiv:2605.04612v1, Proposition 18, printed p. 26 (PDF p. 27)

import Mathlib
import Definitions.hex_a8.hex_80.Def_AxiomaticProportionality_PartyList
import Definitions.hex_a6.hex_c0.Def_AxiomaticProportionality_Axioms
import Definitions.hex_d3.hex_a5.Def_AxiomaticProportionality_VariantNotions

namespace AxiomaticProportionality

/-- **Proposition 18** (arXiv:2605.04612v1, printed p. 26, PDF p. 27), with external Pareto
optimality read over sets of at most `k` candidates (corrected). `EJR+ ∩ exPareto` with its natural
witness is witness-based (the natural witness is a witness function), satisfies individual
discontentment, is a lower quota extension, and satisfies monotonicity and independence of
approval swaps. There is no cohesiveness-based witness function for `EJR+ ∩ exPareto`. -/
theorem proposition_18_ejr_plus_ex_pareto :
    IsWitnessFunction EJRPlusExPareto wEJRPlusExPareto ∧
      IndividualDiscontentment EJRPlusExPareto wEJRPlusExPareto ∧
      LowerQuotaExtension EJRPlusExPareto ∧ Monotonicity EJRPlusExPareto ∧
      IndependenceOfApprovalSwaps EJRPlusExPareto ∧
      ¬∃ w : WitnessFn, CohesivenessBased EJRPlusExPareto w := by sorry

end AxiomaticProportionality
