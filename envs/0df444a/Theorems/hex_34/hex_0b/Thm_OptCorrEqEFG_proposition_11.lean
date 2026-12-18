-- Prove2me | Theorems.hex_34.hex_0b.Thm_OptCorrEqEFG_proposition_11
-- name    : OptCorrEqEFG.proposition_11
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T19:48:17.249911+00:00
-- url     : https://prove2.me/theorems/340bf6fd-bea8-5994-8651-c7db77224714
-- title:
--   Proposition 11 — AFCCE with E_μ(ω) ≥ λ exists iff some S with |S| ≤ |R^AFCCE| + 1 makes Sys(S) solvable (corrected: C3 over R^AFCCE)
-- statement:
--   Given an extensive-form game with perfect recall, a linear objective $\omega$ and a threshold $\lambda$, there exists a correlation plan $\mu$ in AFCCE with $\mathbb E_\mu(\omega)\ge\lambda$ if and only if there exists $S\subseteq\Sigma$ with $|S|\le|\mathcal R^{\mathrm{AFCCE}}|+1$ such that $\mathrm{Sys}(S)$ — (C1(S)), (C2(S)), (C3(S, $\mathcal R^{\mathrm{AFCCE}}$)) and Equations (11), (13), (23), (24) — admits a real solution.
--
--   Differences from the source:
--   - correction: Sys(S) with (C3(S, R^AFCE)) (p. 43) → (C3(S, R^AFCCE)); reason: typo: the AFCCE system is defined on p. 42 with (C3(S, R^AFCCE)); with R^AFCE the AFCCE deviation tuples h(v)[Ī] of (23) would be unconstrained variables
--   - encoding: conditional expectations E_μ(U_i | ·) (quotients by the probability of the event) → inequalities multiplied out by the common denominator; reason: equivalent when the event has positive probability; when it has probability 0 the quotients are undefined and both sides are 0
--   - encoding: variables of Sys(S) indexed by the paper's index sets → real functions on all indices, unconstrained outside the paper's index sets; reason: unused variables occur in no constraint, so solvability is unchanged
--   - encoding: players 1..n, abstract information sets and action sets → players Fin n, information sets and actions numbered 0, 1, …, the tree on a finite node type with labelled parent edges; reason: Lean convention; every finite game has such a description and renaming changes no instance
--   - encoding: h' with h_i(v) = h_i(I)·(I,a')·h' → h_i(v) with its first |h_i(I)| + 1 pairs dropped; reason: equal to the paper's h' for every leaf below I under perfect recall, the only leaves used
-- source:
--   Cheval, Horn, Paul and Shirmohammadi, On the Complexity of the Optimal Correlated Equilibria in Extensive-Form Games, arXiv:2507.11509v2, Proposition 11, p. 43

import Mathlib
import Definitions.hex_28.hex_45.Def_OptCorrEqEFG_CorrEq
import Definitions.hex_9e.hex_e4.Def_OptCorrEqEFG_Sys

set_option autoImplicit false

namespace OptCorrEqEFG

open EFG

/-- **Proposition 11** (Cheval, Horn, Paul and Shirmohammadi, On the Complexity of the Optimal Correlated Equilibria in Extensive-Form Games, arXiv:2507.11509v2, Proposition 11, p. 43). Given an extensive-form game with perfect recall, there
exists a correlation plan `μ` in AFCCE with `E_μ(ω) ≥ λ` if and only if there exists `S ⊆ Σ` with
`|S| ≤ |𝓡^AFCCE| + 1` such that `Sys(S)` admits a solution.

**Formalization Note.** The game is well-formed with perfect recall; `ω` is the linear objective
with rational coefficients `ω_i` and `λ` a rational threshold. `Sys(S)` is `SysAFCCE`: (C1(S)), (C2(S)), (C3(S, 𝓡^AFCCE)) and Equations (11), (13), (23), (24), solvable in real numbers. The paper's statement on p. 43 lists `(C3(S, 𝓡^AFCE))`; the AFCCE system defined on p. 42 uses `(C3(S, 𝓡^AFCCE))`, which is used here (typo). The duplicated phrase "with There exists a correlation plan μ in AFCCE with" of p. 43 is dropped. -/
theorem proposition_11 {V : Type} [Fintype V] [DecidableEq V] (G : EFG V) (hG : G.WellFormed)
    (hPR : G.PerfectRecall) (ω : Fin G.n → ℚ) (lam : ℚ) :
    (∃ μ : G.Prof → ℝ, G.IsPlan μ ∧ G.IsAFCCE μ ∧ (lam : ℝ) ≤ G.expObj μ ω) ↔
      ∃ S : Finset G.Prof, S.card ≤ G.relAFCCE.card + 1 ∧ G.SysAFCCE ω lam S := by sorry

end OptCorrEqEFG
