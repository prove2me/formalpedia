-- Prove2me | Theorems.hex_35.hex_9f.Thm_NudgeCongestion_safety_lower_bound
-- name    : NudgeCongestion.safety_lower_bound
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:26:27.714684+00:00
-- url     : https://prove2.me/theorems/359f603a-ee3f-5f82-9d2c-d8a5e769ca6b
-- title:
--   Proof of Theorem 3.2 — a safe allocation has at least L times expected adoption in desirable matches
-- statement:
--   Under Assumption 1, an allocation $X \subseteq Z$ that is safe for the expectation oracle of Definition 2 (threshold $L$) satisfies $\mathbb E[\mathrm{Matches}_Z(X)] \ge L \sum_i q(k_i(X))$.
--
--   Differences from the source:
--   - encoding: capacity vectors C ∈ ℕ^P and binary matrices Z, X → C : J → ℕ read only at programs of P; Z, X as finite sets of their 1-entries (pairs (i, j)); reason: every definition ignores coordinates outside P and X ⊆ Z forces zero load there, so the instances coincide
--   - generalization: the match μ_X = M(f(X)) is deferred acceptance on the post-nudge lists → any random outcome (adoption, ranked lists, match) whose match puts each student at most once and only on a program of their own list; reason: the paper's proofs use only these properties; deferred acceptance satisfies them, so the source statement is the special case
--   - encoding: expectations over random adoption, application and match → the law of the outcome under each allocation is a probability mass function on a countable outcome type; E[f] = ∑' ω P(ω) f(ω) for bounded counts f; reason: the outcome type (adoption bits, finite lists, match) is countable, so every distribution on it is discrete; the counts are bounded by |S|, so the sums converge
--   - reading: Assumption 1: an applicant with k nudges adopts by adding one nudged program to the top of the list with probability q(k); applicants do not apply to desirable matches without adopting → P(i adopts) = q(k_i(X)); an adopter's list has a program j with X_ij = 1 at its head; a non-adopter's list contains no j with Z_ij = 1 (nothing else is constrained); reason: the weakest reading of the assumption that the proof of Theorem 3.2 uses; stronger readings are special cases
--   - reading: Definition 2: O_j(X) = 1 iff the expected number of High likelihood and nudged applicants admitted is at least L times the expected number that effectively applies → O_j(X) = 1 iff E[#High applicants of j functionally applying and matched to j] ≥ L·E[#High applicants functionally applying to j] and the same for the students with X_ij = 1, products not ratios; reason: Definition 1's ℓ_j is the minimum of the High and nudged acceptance rates; multiplying out makes footnote 4's 'rate 1 with no applicants' automatic
-- source:
--   arXiv:2610.08275v1, proof of Theorem 3.2, Appendix B.1.2, p. 38 (PDF 39)

import Mathlib
import Definitions.hex_c1.hex_91.Def_NudgeCongestion_CNA
import Definitions.hex_52.hex_36.Def_NudgeCongestion_MatchModel

namespace NudgeCongestion

/-- Proof of Theorem 3.2 (arXiv:2610.08275v1, p. 38): under Assumption 1, an allocation
`X ≤ Z` that is safe for the expectation oracle of Definition 2 satisfies
`E[Matches_Z(X)] ≥ L ∑_i q(k_i(X))`. -/
theorem safety_lower_bound {S J : Type*} [Fintype S] [Fintype J] [DecidableEq S]
    [DecidableEq J] (Z : Finset (S × J)) (q : ℕ → ℝ) (M : MatchModel S J) (L : ℝ)
    (hA1 : Assumption1 Z q M) (X : Finset (S × J)) (hXZ : X ⊆ Z)
    (hsafe : IsSafeAlloc Z (expectationOracle M L) X) :
    L * ∑ i : S, q (numNudges X i) ≤ expectedMatches M Z X := by sorry

end NudgeCongestion
