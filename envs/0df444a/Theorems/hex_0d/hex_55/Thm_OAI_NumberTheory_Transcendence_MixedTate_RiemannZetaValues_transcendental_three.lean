-- Prove2me | Theorems.hex_0d.hex_55.Thm_OAI_NumberTheory_Transcendence_MixedTate_RiemannZetaValues_transcendental_three
-- name    : OAI.NumberTheory.Transcendence.MixedTate.RiemannZetaValues.transcendental_three
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-14T15:19:32.823565+00:00
-- url     : https://prove2.me/theorems/0d55c9f0-31fa-5d4a-bebb-54fac0523374
-- title:
--   Theorem 1.1 (the family it concerns) — ζ(3) is transcendental over ℚ
-- statement:
--   OpenAI, p. 1: “**Theorem 1.1.** *The numbers $\pi, \zeta(3), \zeta(5), \zeta(7), \dots$ are algebraically independent over $\overline{\mathbb{Q}}$.*” The paper does not state this result separately: this statement is one of the statements of OpenAI's comparator challenge RiemannZetaValues.lean (result family 382), which concerns the family of numbers named in Theorem 1.1.
--
--   The statement: the complex number `riemannZeta 3`, Mathlib's Riemann zeta function at $3$ (Apéry's constant), is transcendental over $\mathbb Q$, that is, it is not a root of any non-zero polynomial with rational coefficients.
--
--   **Formalization note.** The paper's Theorem 1.1 is the statement `algebraicIndependent_pi_oddZeta`, the goal of this mission. The present statement is a different and weaker Lean statement: it says nothing about $\pi$, about the other values of the family, about algebraic independence, or about the coefficient field $\overline{\mathbb Q}$. It is included because OpenAI's comparator challenge RiemannZetaValues.lean states it, and the paper does not state it.
-- source:
--   OpenAI, Algebraic independence of odd zeta values, OpenAI Math Release preprint, December 11, 2026, https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Algebraic-independence-of-odd-zeta-values-December-11-2026/paper.pdf, p. 1, Theorem 1.1 (the family it concerns; the paper does not state this result separately); Lean statement: OpenAI comparator challenge https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/ComparatorChallenges/RiemannZetaValues.lean (result family 382), Apache License 2.0

import Mathlib.NumberTheory.LSeries.RiemannZeta

namespace OAI.NumberTheory.Transcendence.MixedTate.RiemannZetaValues

theorem transcendental_three : Transcendental ℚ (riemannZeta 3) := by
  sorry

end OAI.NumberTheory.Transcendence.MixedTate.RiemannZetaValues
