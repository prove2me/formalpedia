-- Prove2me | Theorems.hex_29.hex_ad.Thm_OAI_NumberTheory_Transcendence_MixedTate_Hoffman_algebraicIndependent_pi_oddZeta
-- name    : OAI.NumberTheory.Transcendence.MixedTate.Hoffman.algebraicIndependent_pi_oddZeta
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-14T15:20:04.455205+00:00
-- url     : https://prove2.me/theorems/29ad50ca-56a4-5b3b-89d2-e09cef2aed61
-- title:
--   Theorem 1.1 — π, ζ(3), ζ(5), ζ(7), … are algebraically independent over the algebraic numbers
-- statement:
--   OpenAI, p. 1: “**Theorem 1.1.** *The numbers $\pi, \zeta(3), \zeta(5), \zeta(7), \dots$ are algebraically independent over $\overline{\mathbb{Q}}$.*”
--
--   The statement: the family of complex numbers indexed by `Option ℕ`, which sends `none` to $\pi$ and `some n` to $\zeta(2n+3)$ (Mathlib's `riemannZeta` at the complex number $2n+3$), is algebraically independent over $\overline{\mathbb{Q}}$, written `ℚ̄` and defined in the statement as `algebraicClosure ℚ ℂ`, the subfield of $\mathbb C$ of algebraic numbers. The indices $n = 0, 1, 2, \dots$ give $\zeta(3), \zeta(5), \zeta(7), \dots$, so the family consists of $\pi$ and all odd zeta values from $\zeta(3)$ on.
--
--   **Formalization note.** The paper's list of numbers is a family indexed by `Option ℕ` here; algebraic independence of a family also asserts that its members are pairwise distinct, as for a list of numbers. The paper's equivalent assertion over $\mathbb Q$ is not stated separately (it is explained on p. 1).
-- source:
--   OpenAI, Algebraic independence of odd zeta values, OpenAI Math Release preprint, December 11, 2026, https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Algebraic-independence-of-odd-zeta-values-December-11-2026/paper.pdf, p. 1, Theorem 1.1; Lean statement: OpenAI comparator challenge https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/ComparatorChallenges/HoffmanBasis.lean (result family 382), Apache License 2.0

import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.RingTheory.AlgebraicIndependent.Defs

namespace OAI.NumberTheory.Transcendence.MixedTate.Hoffman

local notation "ℚ̄" => algebraicClosure ℚ ℂ

theorem algebraicIndependent_pi_oddZeta :
    AlgebraicIndependent ℚ̄ (fun
      | (none : Option ℕ) => (Real.pi : ℂ)
      | some n => riemannZeta (2 * n + 3)) := by
  sorry

end OAI.NumberTheory.Transcendence.MixedTate.Hoffman
