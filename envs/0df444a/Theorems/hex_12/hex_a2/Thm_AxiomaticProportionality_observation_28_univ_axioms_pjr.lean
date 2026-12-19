-- Prove2me | Theorems.hex_12.hex_a2.Thm_AxiomaticProportionality_observation_28_univ_axioms_pjr
-- name    : AxiomaticProportionality.observation_28_univ_axioms_pjr
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:37:12.045573+00:00
-- url     : https://prove2.me/theorems/12a2ca04-9377-5cc2-a543-9ee29fe22ea5
-- title:
--   Observation 28 — univ satisfies all axioms of Theorem 2 except lower quota
-- statement:
--   The universal notion univ satisfies monotonicity, robustness to fully satisfied voters and independence of losers. It does not satisfy lower quota for party-lists.
--
--   Differences from the source:
--   - encoding: instances I = (N, A, C, k) with N = [n] (n ∈ ℕ⁺), a finite candidate set C, ballots A_i ⊆ C, k ∈ ℕ⁺ and m ≥ k; restrictions I|C′ for |C′| ≥ k → Instance with voters Fin n (0 < n), candidates a Finset ℕ, A i ⊆ C, 0 < k ≤ |C|; a ProportionalityNotion bundles f(I) ⊆ (C choose k); I.restrict C′ h takes the proof h : k ≤ |C′| as a quantified hypothesis; reason: every finite candidate set is in bijection with a finite set of naturals and every renaming is expressible, so the instance class is the same up to relabelling; the size proof always exists where it is quantified
--   - encoding: LQ(I): |W ∩ C_x| ≥ min(⌊k n_x/n⌋, |C_x|) for every party C_x → for every voter i: min(k·|{j : A_j = A_i}| / n, |A_i|) ≤ |W ∩ A_i| (floor division in ℕ); reason: a party without voters imposes min(0, ·) = 0 and every party with voters is the ballot of each of its voters; LQ(I) is the same set on party-list instances
-- source:
--   Dong, Peters, An Axiomatic Analysis of Proportionality Notions in Approval-Based Multiwinner Voting, arXiv:2605.04612v1, Observation 28, printed p. 32 (PDF p. 33)

import Mathlib
import Definitions.hex_a8.hex_80.Def_AxiomaticProportionality_PartyList
import Definitions.hex_a6.hex_c0.Def_AxiomaticProportionality_Axioms

namespace AxiomaticProportionality

/-- **Observation 28** (arXiv:2605.04612v1, printed p. 32, PDF p. 33). The universal notion `univ`
satisfies monotonicity, robustness to fully satisfied voters and independence of losers, but not
lower quota for party-lists. -/
theorem observation_28_univ_axioms_pjr :
    Monotonicity univNotion ∧ RobustnessToFullySatisfied univNotion ∧ IndependenceOfLosers univNotion ∧
      ¬LowerQuota univNotion := by sorry

end AxiomaticProportionality
