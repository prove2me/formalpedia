-- Prove2me | Theorems.hex_2f.hex_1e.Thm_NudgeCongestion_theorem_B_2
-- name    : NudgeCongestion.theorem_B_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:27:34.699861+00:00
-- url     : https://prove2.me/theorems/2f1e7728-58e1-59d4-807b-87a78c801ce0
-- title:
--   Theorem B.2 — concavity maximizes the number of students with at least one nudge
-- statement:
--   Let $C \le \bar c$ and let $u$ be increasing and discretely concave with $u(0) = 0$. (1) There is an optimizer $X^\star$ of (4) (that is, of $\mathrm{CNA}(C, u)$) with $\mathrm{Cov}(X^\star) = \mathrm{Cov}_{\max}(Z, C)$; in particular $\mathrm{Cov}(X^\star) \ge \mathrm{Cov}(\tilde X)$ for every optimizer $\tilde X$ of the linear problem (3). (2) If moreover $u(1) - u(0) > u(2) - u(1)$, every optimizer $X^\star$ of (4) satisfies $\mathrm{Cov}(X^\star) = \mathrm{Cov}_{\max}(Z, C)$. Here "$\mathrm{Cov}(X) = \mathrm{Cov}_{\max}(Z, C)$" means $\mathrm{Cov}(X)$ is the maximum of $\{\mathrm{Cov}(Y) : Y \text{ feasible}, N(Y) = B\}$, which includes that this set is nonempty.
--
--   Differences from the source:
--   - encoding: capacity vectors C ∈ ℕ^P and binary matrices Z, X → C : J → ℕ read only at programs of P; Z, X as finite sets of their 1-entries (pairs (i, j)); reason: every definition ignores coordinates outside P and X ⊆ Z forces zero load there, so the instances coincide
--   - encoding: Cov_max(Z, C) := max{Cov(X) : X satisfies (2), N(X) = B} → IsCovMax Z C m: m is attained by a full-utilization feasible allocation and bounds every one; reason: avoids a default value on an empty set; the conclusion asserts the maximum exists
--   - encoding: u : ℤ≥0 → ℝ≥0 → u : ℕ → ℝ with no separate nonnegativity hypothesis; reason: u(0) = 0 and monotonicity already give u ≥ 0
-- source:
--   arXiv:2610.08275v1, Theorem B.2, p. 35 (PDF 36)

import Mathlib
import Definitions.hex_c1.hex_91.Def_NudgeCongestion_CNA
import Definitions.hex_be.hex_c3.Def_NudgeCongestion_Cov

namespace NudgeCongestion

/-- Theorem B.2 (arXiv:2610.08275v1, p. 35).  For `C ≤ c̄` and `u` increasing, discretely concave
with `u(0) = 0`: (1) some optimizer `X★` of (4) has `Cov(X★) = Cov_max(Z, C)`, and
`Cov(X★) ≥ Cov(X̃)` for every optimizer `X̃` of the linear problem (3); (2) if moreover
`u(1) - u(0) > u(2) - u(1)`, every optimizer of (4) has `Cov = Cov_max(Z, C)`.
Problem (4) is `CNA(C, u)`; "`Cov(X) = Cov_max(Z, C)`" is `IsCovMax Z C (coverage X)`. -/
theorem theorem_B_2 {S J : Type*} [Fintype S] [Fintype J] [DecidableEq S] [DecidableEq J]
    (Z : Finset (S × J)) (C : J → ℕ) (u : ℕ → ℝ)
    (hC : capLE Z C (cbar Z)) (hmono : Monotone u) (hconc : DiscConcave u) (hu0 : u 0 = 0) :
    (∃ Xs : Finset (S × J), IsCNAOpt Z C u Xs ∧ IsCovMax Z C (coverage Xs) ∧
      ∀ Xt : Finset (S × J), IsLinearOpt Z C Xt → coverage Xt ≤ coverage Xs) ∧
    (u 2 - u 1 < u 1 - u 0 →
      ∀ Xs : Finset (S × J), IsCNAOpt Z C u Xs → IsCovMax Z C (coverage Xs)) := by sorry

end NudgeCongestion
