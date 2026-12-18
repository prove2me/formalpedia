-- Prove2me | Theorems.hex_1b.hex_c9.Thm_AxiomaticProportionality_theorem_4_refines_ejr_plus
-- name    : AxiomaticProportionality.theorem_4_refines_ejr_plus
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:37:17.658288+00:00
-- url     : https://prove2.me/theorems/1bc90298-0f12-5caf-8714-27e1bad6af03
-- title:
--   Theorem 4 — the five axioms force EJR+, and EJR+ satisfies them
-- statement:
--   Every proportionality notion $f$ that satisfies independence of losers, monotonicity, robustness to fully satisfied voters, independence of approval swaps and lower quota for party-lists refines EJR+. Further, EJR+ satisfies all five axioms.
--
--   Differences from the source:
--   - encoding: instances I = (N, A, C, k) with N = [n] (n ∈ ℕ⁺), a finite candidate set C, ballots A_i ⊆ C, k ∈ ℕ⁺ and m ≥ k; restrictions I|C′ for |C′| ≥ k → Instance with voters Fin n (0 < n), candidates a Finset ℕ, A i ⊆ C, 0 < k ≤ |C|; a ProportionalityNotion bundles f(I) ⊆ (C choose k); I.restrict C′ h takes the proof h : k ≤ |C′| as a quantified hypothesis; reason: every finite candidate set is in bijection with a finite set of naturals and every renaming is expressible, so the instance class is the same up to relabelling; the size proof always exists where it is quantified
--   - encoding: rational thresholds |N′| ≥ ℓn/k, |N′| ≥ |T|n/k, |N′| > ℓn/(k+1) → ℓ·n ≤ k·|N′|, |T|·n ≤ k·|N′|, ℓ·n < (k+1)·|N′| in ℕ; reason: k > 0, so cross-multiplication is an equivalence
--   - encoding: LQ(I): |W ∩ C_x| ≥ min(⌊k n_x/n⌋, |C_x|) for every party C_x → for every voter i: min(k·|{j : A_j = A_i}| / n, |A_i|) ≤ |W ∩ A_i| (floor division in ℕ); reason: a party without voters imposes min(0, ·) = 0 and every party with voters is the ballot of each of its voters; LQ(I) is the same set on party-list instances
-- source:
--   Dong, Peters, An Axiomatic Analysis of Proportionality Notions in Approval-Based Multiwinner Voting, arXiv:2605.04612v1, Theorem 4, printed p. 12 (PDF p. 13); Part 2 printed p. 22

import Mathlib
import Definitions.hex_a8.hex_80.Def_AxiomaticProportionality_PartyList
import Definitions.hex_a6.hex_c0.Def_AxiomaticProportionality_Axioms
import Definitions.hex_de.hex_f9.Def_AxiomaticProportionality_JRNotions

namespace AxiomaticProportionality

/-- **Theorem 4** (arXiv:2605.04612v1, printed p. 12, PDF p. 13; Part 2 printed p. 22, PDF p. 23).
Every proportionality notion `f` satisfying independence of losers, monotonicity, robustness to
fully satisfied voters, independence of approval swaps and lower quota for party-lists refines
EJR+ (`f ⊆ EJR+`); further, EJR+ satisfies all five axioms. -/
theorem theorem_4_refines_ejr_plus :
    (∀ f : ProportionalityNotion, IndependenceOfLosers f → Monotonicity f →
        RobustnessToFullySatisfied f → IndependenceOfApprovalSwaps f → LowerQuota f →
          Refines f EJRPlus) ∧
      (IndependenceOfLosers EJRPlus ∧ Monotonicity EJRPlus ∧ RobustnessToFullySatisfied EJRPlus ∧
        IndependenceOfApprovalSwaps EJRPlus ∧ LowerQuota EJRPlus) := by sorry

end AxiomaticProportionality
