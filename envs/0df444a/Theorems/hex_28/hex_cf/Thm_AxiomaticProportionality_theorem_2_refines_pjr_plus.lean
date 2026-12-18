-- Prove2me | Theorems.hex_28.hex_cf.Thm_AxiomaticProportionality_theorem_2_refines_pjr_plus
-- name    : AxiomaticProportionality.theorem_2_refines_pjr_plus
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:38:51.324041+00:00
-- url     : https://prove2.me/theorems/28cfc96c-b4fe-5cca-baf9-9c781a465c3b
-- title:
--   Theorem 2 — the four axioms force PJR+, and PJR+ satisfies them
-- statement:
--   Every proportionality notion $f$ that satisfies independence of losers, monotonicity, robustness to fully satisfied voters and lower quota for party-lists refines PJR+: $f(\mathcal I)\subseteq\mathrm{PJR+}(\mathcal I)$ for every instance. Further, PJR+ satisfies all four axioms.
--
--   Differences from the source:
--   - encoding: instances I = (N, A, C, k) with N = [n] (n ∈ ℕ⁺), a finite candidate set C, ballots A_i ⊆ C, k ∈ ℕ⁺ and m ≥ k; restrictions I|C′ for |C′| ≥ k → Instance with voters Fin n (0 < n), candidates a Finset ℕ, A i ⊆ C, 0 < k ≤ |C|; a ProportionalityNotion bundles f(I) ⊆ (C choose k); I.restrict C′ h takes the proof h : k ≤ |C′| as a quantified hypothesis; reason: every finite candidate set is in bijection with a finite set of naturals and every renaming is expressible, so the instance class is the same up to relabelling; the size proof always exists where it is quantified
--   - encoding: rational thresholds |N′| ≥ ℓn/k, |N′| ≥ |T|n/k, |N′| > ℓn/(k+1) → ℓ·n ≤ k·|N′|, |T|·n ≤ k·|N′|, ℓ·n < (k+1)·|N′| in ℕ; reason: k > 0, so cross-multiplication is an equivalence
--   - encoding: LQ(I): |W ∩ C_x| ≥ min(⌊k n_x/n⌋, |C_x|) for every party C_x → for every voter i: min(k·|{j : A_j = A_i}| / n, |A_i|) ≤ |W ∩ A_i| (floor division in ℕ); reason: a party without voters imposes min(0, ·) = 0 and every party with voters is the ballot of each of its voters; LQ(I) is the same set on party-list instances
-- source:
--   Dong, Peters, An Axiomatic Analysis of Proportionality Notions in Approval-Based Multiwinner Voting, arXiv:2605.04612v1, Theorem 2, printed p. 9 (PDF p. 10)

import Mathlib
import Definitions.hex_a8.hex_80.Def_AxiomaticProportionality_PartyList
import Definitions.hex_a6.hex_c0.Def_AxiomaticProportionality_Axioms
import Definitions.hex_de.hex_f9.Def_AxiomaticProportionality_JRNotions

namespace AxiomaticProportionality

/-- **Theorem 2** (arXiv:2605.04612v1, printed p. 9, PDF p. 10). Every proportionality notion `f`
satisfying independence of losers, monotonicity, robustness to fully satisfied voters and lower
quota for party-lists refines PJR+ (`f ⊆ PJR+`); further, PJR+ satisfies all four axioms. -/
theorem theorem_2_refines_pjr_plus :
    (∀ f : ProportionalityNotion, IndependenceOfLosers f → Monotonicity f →
        RobustnessToFullySatisfied f → LowerQuota f → Refines f PJRPlus) ∧
      (IndependenceOfLosers PJRPlus ∧ Monotonicity PJRPlus ∧ RobustnessToFullySatisfied PJRPlus ∧
        LowerQuota PJRPlus) := by sorry

end AxiomaticProportionality
