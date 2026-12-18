-- Prove2me | Theorems.hex_28.hex_0f.Thm_OptCorrEqEFG_theorem_1
-- name    : OptCorrEqEFG.theorem_1
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T19:55:52.36984+00:00
-- url     : https://prove2.me/theorems/280fe17a-3023-50c7-a6dd-016b64df42c4
-- title:
--   Theorem 1 — Threshold-NFCE in multiplayer extensive-form games is PSPACE-hard
-- statement:
--   The Threshold problem for normal-form correlated equilibria (NFCE) in multiplayer extensive-form games with the number of players given as input is PSPACE-hard: every language decidable in polynomial space reduces, by a polynomial-time many-one reduction, to the problem "given an extensive-form game $G$ with perfect recall and chance nodes, a linear objective $\omega$ and a threshold $\lambda$, is there an NFCE $\mu$ of $G$ with $\mathbb E_\mu(\omega)\ge\lambda$?".
--
--   Differences from the source:
--   - encoding: players 1..n, abstract information sets and action sets → players Fin n, information sets and actions numbered 0, 1, …, the tree on a finite node type with labelled parent edges; reason: Lean convention; every finite game has such a description and renaming changes no instance
--   - encoding: rationals and n in binary, encoding of games unspecified → one explicit injective binary code (published fNat/fRat/fList, two bits per letter); reason: any standard binary encoding; this one is linear in the bit size of the game
--   - encoding: linear objective ω: ℝⁿ → ℝ → ω(x) = Σ_i ω_i x_i with rational ω_i given in binary; reason: an input must be finite; rational coefficients as for all other numbers of the instance
--   - encoding: conditional expectations E_μ(U_i | ·) (quotients by the probability of the event) → inequalities multiplied out by the common denominator; reason: equivalent when the event has positive probability; when it has probability 0 the quotients are undefined and both sides are 0
--   - reading: PSPACE-hard (reduction notion not stated) → published PSPACEHard: polynomial-time many-one reductions (TM2 machines) from every PSPACE language; reason: the standard notion; the paper's proof (Propositions 4 and 5) is such a reduction
-- source:
--   Cheval, Horn, Paul and Shirmohammadi, On the Complexity of the Optimal Correlated Equilibria in Extensive-Form Games, arXiv:2507.11509v2, Theorem 1, p. 6

import Mathlib
import Definitions.hex_b8.hex_b6.Def_OptCorrEqEFG_Problems
import Definitions.hex_3c.hex_01.Def_OptimalQueuingComplexity_Restless_PSPACEComplete

set_option autoImplicit false

namespace OptCorrEqEFG

/-- **Theorem 1** (Cheval, Horn, Paul and Shirmohammadi, On the Complexity of the Optimal Correlated Equilibria in Extensive-Form Games, arXiv:2507.11509v2, Theorem 1, p. 6; restated pp. 12, 27, 30). The Threshold problem for
normal-form correlated equilibria (NFCE) in multiplayer extensive-form games with the number of
players given as input is PSPACE-hard.

**Formalization Note.** An instance is `(G, ω, λ)`: a well-formed game with perfect recall and
chance nodes, `n` players with `n` part of the input, rational probabilities and payoffs, the
`n` rational coefficients of a linear objective `ω` and a rational threshold `λ`, written in
binary by `ThrData.encBool`. The yes-instances are those with a correlation plan `μ` that is an
NFCE (Appendix B.1, multiplied out) with `E_μ(ω) ≥ λ`. PSPACE-hardness is the published
`OptimalQueuingComplexity.Restless.PSPACEHard`: every language in PSPACE reduces to the problem by
a polynomial-time many-one reduction (Mathlib's `TM2ComputableInPolyTime`). -/
theorem theorem_1 :
    OptimalQueuingComplexity.Restless.PSPACEHard (fun x : ThrInst => x.1.encBool)
      (Threshold nfce) := by sorry

end OptCorrEqEFG
