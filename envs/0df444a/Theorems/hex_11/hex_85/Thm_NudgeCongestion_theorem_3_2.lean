-- Prove2me | Theorems.hex_11.hex_85.Thm_NudgeCongestion_theorem_3_2
-- name    : NudgeCongestion.theorem_3_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:26:31.479489+00:00
-- url     : https://prove2.me/theorems/118552a0-8fe9-574a-930a-97489bff98dc
-- title:
--   Theorem 3.2 — CNA maximizes a lower bound on matches
-- statement:
--   Suppose Assumption 1. If the allocation $X^*$ is safe for the expectation oracle of Definition 2 (threshold $L$) and is an optimum of $\mathrm{CNA}(C, u)$ for some increasing, strictly discretely concave $u \ge 0$, then
--   $$\mathbb E[\mathrm{Matches}_Z(X^*)] \ge L \cdot \max_{X \text{ feasible for } Z, C} \mathbb E[\mathrm{Matches}_Z(X)],$$
--   the maximum being attained.
--
--   Differences from the source:
--   - encoding: capacity vectors C ∈ ℕ^P and binary matrices Z, X → C : J → ℕ read only at programs of P; Z, X as finite sets of their 1-entries (pairs (i, j)); reason: every definition ignores coordinates outside P and X ⊆ Z forces zero load there, so the instances coincide
--   - generalization: the match μ_X = M(f(X)) is deferred acceptance on the post-nudge lists → any random outcome (adoption, ranked lists, match) whose match puts each student at most once and only on a program of their own list; reason: the paper's proofs use only these properties; deferred acceptance satisfies them, so the source statement is the special case
--   - encoding: expectations over random adoption, application and match → the law of the outcome under each allocation is a probability mass function on a countable outcome type; E[f] = ∑' ω P(ω) f(ω) for bounded counts f; reason: the outcome type (adoption bits, finite lists, match) is countable, so every distribution on it is discrete; the counts are bounded by |S|, so the sums converge
--   - reading: Assumption 1: an applicant with k nudges adopts by adding one nudged program to the top of the list with probability q(k); applicants do not apply to desirable matches without adopting → P(i adopts) = q(k_i(X)); an adopter's list has a program j with X_ij = 1 at its head; a non-adopter's list contains no j with Z_ij = 1 (nothing else is constrained); reason: the weakest reading of the assumption that the proof of Theorem 3.2 uses; stronger readings are special cases
--   - reading: Definition 2: O_j(X) = 1 iff the expected number of High likelihood and nudged applicants admitted is at least L times the expected number that effectively applies → O_j(X) = 1 iff E[#High applicants of j functionally applying and matched to j] ≥ L·E[#High applicants functionally applying to j] and the same for the students with X_ij = 1, products not ratios; reason: Definition 1's ℓ_j is the minimum of the High and nudged acceptance rates; multiplying out makes footnote 4's 'rate 1 with no applicants' automatic
--   - reading: X* maximizes CNA(C, u) 'for any increasing and strictly discretely concave u' → X* is an optimum of CNA(C, u) for the given u, and u ranges over every such u (with u ≥ 0, the codomain of CNA's u); reason: by Theorem B.1 the optima are the same for all such u, so 'for any' and 'for some' agree
-- source:
--   arXiv:2610.08275v1, Theorem 3.2, p. 9 (PDF 10)

import Mathlib
import Definitions.hex_c1.hex_91.Def_NudgeCongestion_CNA
import Definitions.hex_52.hex_36.Def_NudgeCongestion_MatchModel

namespace NudgeCongestion

/-- Theorem 3.2 (arXiv:2610.08275v1, p. 9).  Under Assumption 1, if the allocation `X*` is safe
(for the expectation oracle of Definition 2) and is an optimum of `CNA(C, u)` for an increasing,
strictly discretely concave `u`, then
`E[Matches_Z(X*)] ≥ L · max {E[Matches_Z(X)] : X feasible for Z, C}`, the maximum being
attained. -/
theorem theorem_3_2 {S J : Type*} [Fintype S] [Fintype J] [DecidableEq S] [DecidableEq J]
    (Z : Finset (S × J)) (C : J → ℕ) (u : ℕ → ℝ) (q : ℕ → ℝ) (M : MatchModel S J) (L : ℝ)
    (Xs : Finset (S × J))
    (hA1 : Assumption1 Z q M) (hu : IsCNAUtility u) (hopt : IsCNAOpt Z C u Xs)
    (hsafe : IsSafeAlloc Z (expectationOracle M L) Xs) :
    ∃ m : ℝ,
      IsGreatest {v : ℝ | ∃ X : Finset (S × J), IsFeasible Z C X ∧
        v = expectedMatches M Z X} m ∧
      L * m ≤ expectedMatches M Z Xs := by sorry

end NudgeCongestion
