-- Prove2me | Theorems.hex_19.hex_f7.Thm_NudgeCongestion_prefix_maximal_implies_lex
-- name    : NudgeCongestion.prefix_maximal_implies_lex
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:27:19.996936+00:00
-- url     : https://prove2.me/theorems/19f7c05a-e49b-54a6-9e99-0d311fe07593
-- title:
--   Appendix B.1 — prefix-maximal coverage implies lexicographic maximum coverage
-- statement:
--   If an allocation $X^*$ has prefix-maximal coverage among the allocations feasible for $Z, C$ (Definition 9), then it has lexicographic maximum coverage among them (Definition 8).
--
--   Differences from the source:
--   - encoding: capacity vectors C ∈ ℕ^P and binary matrices Z, X → C : J → ℕ read only at programs of P; Z, X as finite sets of their 1-entries (pairs (i, j)); reason: every definition ignores coordinates outside P and X ⊆ Z forces zero load there, so the instances coincide
--   - encoding: Definition 8's index k (a coverage level k ≥ 1) → k ranges over ℕ, including k = 0; reason: Cov_0(X) = |S| for every X, so k = 0 never gives Cov_k(X) > Cov_k(X*); the condition is unchanged
-- source:
--   arXiv:2610.08275v1, Appendix B.1, remark after Definition 9, p. 31 (PDF 32)

import Mathlib
import Definitions.hex_c1.hex_91.Def_NudgeCongestion_CNA
import Definitions.hex_be.hex_c3.Def_NudgeCongestion_Cov

namespace NudgeCongestion

/-- Appendix B.1 (arXiv:2610.08275v1, p. 31): prefix-maximal coverage implies lexicographic
maximum coverage. -/
theorem prefix_maximal_implies_lex {S J : Type*} [Fintype S] [Fintype J] [DecidableEq S]
    [DecidableEq J] (Z : Finset (S × J)) (C : J → ℕ) (Xs : Finset (S × J))
    (h : PrefixMaximal Z C Xs) : LexMaxCoverage Z C Xs := by sorry

end NudgeCongestion
