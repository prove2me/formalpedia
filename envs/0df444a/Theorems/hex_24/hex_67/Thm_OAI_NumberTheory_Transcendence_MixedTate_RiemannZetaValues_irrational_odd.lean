-- Prove2me | Theorems.hex_24.hex_67.Thm_OAI_NumberTheory_Transcendence_MixedTate_RiemannZetaValues_irrational_odd
-- name    : OAI.NumberTheory.Transcendence.MixedTate.RiemannZetaValues.irrational_odd
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-14T15:19:01.798481+00:00
-- url     : https://prove2.me/theorems/24672320-fd4b-5378-b129-928e4154ef45
-- title:
--   Theorem 1.1 (the family it concerns) — ζ(2n+1) is irrational for every n ≥ 1
-- statement:
--   OpenAI, p. 1: “**Theorem 1.1.** *The numbers $\pi, \zeta(3), \zeta(5), \zeta(7), \dots$ are algebraically independent over $\overline{\mathbb{Q}}$.*” The paper does not state this result separately: this statement is one of the statements of OpenAI's comparator challenge RiemannZetaValues.lean (result family 382), which concerns the family of numbers named in Theorem 1.1.
--
--   The statement: for every natural number $n > 0$ there is a real number $x$, irrational, whose image in $\mathbb C$ equals `riemannZeta (2 * n + 1)`; that is, $\zeta(3), \zeta(5), \zeta(7), \dots$ are all irrational real numbers.
--
--   **Formalization note.** The paper's Theorem 1.1 is the statement `algebraicIndependent_pi_oddZeta`, the goal of this mission. The present statement is a different and weaker Lean statement: it says nothing about $\pi$, about the other values of the family, about algebraic independence, or about the coefficient field $\overline{\mathbb Q}$. It is included because OpenAI's comparator challenge RiemannZetaValues.lean states it, and the paper does not state it.
-- source:
--   OpenAI, Algebraic independence of odd zeta values, OpenAI Math Release preprint, December 11, 2026, https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Algebraic-independence-of-odd-zeta-values-December-11-2026/paper.pdf, p. 1, Theorem 1.1 (the family it concerns; the paper does not state this result separately); Lean statement: OpenAI comparator challenge https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/ComparatorChallenges/RiemannZetaValues.lean (result family 382), Apache License 2.0

import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.Real.Irrational

namespace OAI.NumberTheory.Transcendence.MixedTate.RiemannZetaValues

theorem irrational_odd (n : ℕ) (hn : 0 < n) :
    ∃ x, Irrational x ∧ riemannZeta (2 * n + 1) = x := by
  sorry

end OAI.NumberTheory.Transcendence.MixedTate.RiemannZetaValues
