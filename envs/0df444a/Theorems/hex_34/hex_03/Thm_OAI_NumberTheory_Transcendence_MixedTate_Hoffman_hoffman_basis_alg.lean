-- Prove2me | Theorems.hex_34.hex_03.Thm_OAI_NumberTheory_Transcendence_MixedTate_Hoffman_hoffman_basis_alg
-- name    : OAI.NumberTheory.Transcendence.MixedTate.Hoffman.hoffman_basis_alg
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-14T15:16:28.424302+00:00
-- url     : https://prove2.me/theorems/34034aff-3859-5a20-bf0c-76d21fe0762e
-- title:
--   Theorem 1.2 (E = ℚ̄) — the Hoffman family is a basis of the algebra of multiple zeta values over the algebraic numbers
-- statement:
--   OpenAI, p. 1: “**Theorem 1.2.** *Let $E = \mathbb{Q}$ or $\overline{\mathbb{Q}}$. The Hoffman family $\left(\zeta(u)\right)_{u \in \{2,3\}^*}$ is an $E$-basis of the $E$-algebra of multiple zeta values. In each weight $w$ the corresponding subfamily is a basis for the $E$-span of all multiple zeta values of weight $w$.*”
--
--   The statement is `HoffmanBasisOver ℚ̄` of the bundle `Def_HoffmanBasis`, with `ℚ̄` defined in the statement as `algebraicClosure ℚ ℂ`, the subfield of $\mathbb C$ of algebraic numbers: the case $E = \overline{\mathbb Q}$ of Theorem 1.2. Its three conjuncts are those described for `hoffman_basis_rat`, with $\overline{\mathbb Q}$ in place of $\mathbb Q$ (spans and the subalgebra are taken over $\overline{\mathbb Q}$, the dimension of each weight space is over $\overline{\mathbb Q}$).
--
--   **Formalization note.** As for `hoffman_basis_rat`: a basis is stated as independence of the whole family with equalities of spans, and the dimension formula, derived in the paper on pp. 1–2, is included in the Lean statement.
-- source:
--   OpenAI, Algebraic independence of odd zeta values, OpenAI Math Release preprint, December 11, 2026, https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Algebraic-independence-of-odd-zeta-values-December-11-2026/paper.pdf, p. 1, Theorem 1.2 (E = Q-bar); Lean statement: OpenAI comparator challenge https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/ComparatorChallenges/HoffmanBasis.lean (result family 382), Apache License 2.0

import Mathlib.Algebra.Algebra.Rat
import Mathlib.FieldTheory.AlgebraicClosure
import Definitions.hex_8d.hex_bb.Def_HoffmanBasis

namespace OAI.NumberTheory.Transcendence.MixedTate.Hoffman

local notation "ℚ̄" => algebraicClosure ℚ ℂ

theorem hoffman_basis_alg : HoffmanBasisOver ℚ̄ := by
  sorry

end OAI.NumberTheory.Transcendence.MixedTate.Hoffman
