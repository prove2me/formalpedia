-- Prove2me | Theorems.hex_3f.hex_03.Thm_OptCorrEqEFG_theorem_2
-- name    : OptCorrEqEFG.theorem_2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T19:56:25.297056+00:00
-- url     : https://prove2.me/theorems/3f03f487-12b6-5db0-a310-a7f75bff8ee7
-- title:
--   Theorem 2 — Threshold-Nash in multiplayer extensive-form games is ∃R-complete
-- statement:
--   The Threshold problem for Nash equilibria in multiplayer extensive-form games with chance nodes and the number of players given as input — is there a behavioral Nash equilibrium $\tau$ with $\mathbb E_\tau(\omega)\ge\lambda$? — is $\exists\mathbb R$-complete: it reduces to the existential theory of the reals and the existential theory of the reals reduces to it, by polynomial-time many-one reductions.
--
--   Differences from the source:
--   - encoding: players 1..n, abstract information sets and action sets → players Fin n, information sets and actions numbered 0, 1, …, the tree on a finite node type with labelled parent edges; reason: Lean convention; every finite game has such a description and renaming changes no instance
--   - encoding: rationals and n in binary, encoding of games unspecified → one explicit injective binary code (published fNat/fRat/fList, two bits per letter); reason: any standard binary encoding; this one is linear in the bit size of the game
--   - encoding: linear objective ω: ℝⁿ → ℝ → ω(x) = Σ_i ω_i x_i with rational ω_i given in binary; reason: an input must be finite; rational coefficients as for all other numbers of the instance
--   - reading: "expected value of the objective function greater than λ" (p. 51 text) → E_τ(ω) ≥ λ; reason: constraint (40) and the Threshold problem use ≥
--   - reading: ∃R-complete (reduction notion not stated) → published QuasiStrictNE.Supplement.ERComplete: poly-time many-one reductions to and from ETR; reason: the standard notion
-- source:
--   Cheval, Horn, Paul and Shirmohammadi, On the Complexity of the Optimal Correlated Equilibria in Extensive-Form Games, arXiv:2507.11509v2, Theorem 2, p. 6

import Mathlib
import Definitions.hex_b8.hex_b6.Def_OptCorrEqEFG_Problems
import Definitions.hex_b9.hex_11.Def_QuasiStrictNE_Supplement_ERComplete

set_option autoImplicit false

namespace OptCorrEqEFG

/-- **Theorem 2** (Cheval, Horn, Paul and Shirmohammadi, On the Complexity of the Optimal Correlated Equilibria in Extensive-Form Games, arXiv:2507.11509v2, Theorem 2, p. 6; restated pp. 18, 51). The Threshold problem for Nash
equilibria in multiplayer extensive-form games with chance nodes and the number of players given
as input is ∃R-complete.

**Formalization Note.** The problem is the language `thrLang ThresholdNash` of the binary codes of
the instances `(G, ω, λ)` (well-formed games with perfect recall) that have a behavioral Nash
equilibrium `τ` with `E_τ(ω) ≥ λ` (p. 51, (40)); "greater than λ" in the text of p. 51 is the
non-strict `≥` of (40). ∃R-completeness is the published `QuasiStrictNE.Supplement.ERComplete`:
polynomial-time many-one reductions to and from the existential theory of the reals. -/
theorem theorem_2 : QuasiStrictNE.Supplement.ERComplete (thrLang ThresholdNash) := by sorry

end OptCorrEqEFG
