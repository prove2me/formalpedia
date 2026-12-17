-- Prove2me | Theorems.hex_0d.hex_a3.Thm_OAI_NumberTheory_EffectiveVojta_Solvers_coverage
-- name    : OAI.NumberTheory.EffectiveVojta.Solvers.coverage
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-14T22:12:56.220805+00:00
-- url     : https://prove2.me/theorems/0da3212a-53f5-5c25-8b5f-91b09140ad8e
-- title:
--   §1.1 — every problem of Theorem A has a finite encoding
-- statement:
--   OpenAI, p. 2, after Theorem A: “All presentations are finite. We assume the asserted geometric properties of the data. The algorithm need not decide them.” The paper does not number a statement that the data of Theorem A can be given by finite codes; the finite codes are the input format of the Lean statements of Theorem A, and this statement says that every instance of the data has one.
--
--   The statement says that for every problem $P$ (`Problem` of the bundle) there are an element $\alpha$ of its number field and an input code $u$ such that $u$ encodes $(P, \alpha)$ (`Problem.Encoded`): $u$ gives the minimal polynomial of $\alpha$ with $K = \mathbb Q(\alpha)$, the degree bound and the tolerance of $P$, and for each patch of $P$ in order the equations of the patch, the codes of the two height presentations and the code of the contact datum. Nothing is said about uniqueness or the size of $u$.
--
--   **Formalization note.** The paper says only that all presentations are finite and that the algorithm need not decide the asserted geometric properties; the integer codes are the formalization's own reading of “finite”. The geometric properties (smooth, proper, normal crossings, …) are fields of `Problem`, so the statement concerns data having them. The paper's two exclusion sets $S \subseteq S_0$ are collapsed into the one finite set of excluded places of the counting model, and the closed subscheme $\mathcal D$ of the model is a closed subset. A code “encodes” a height presentation or the contact datum when the outputs of its recipes, over all fields, are nonempty and contained in the coded value lists; the bundle's definition of `Problem.Encoded` gives the exact conditions. The statement is vacuous only if there is no `Problem`; a code is more than finiteness, since it also fixes the primitive element and degree bound. The Lean statement expresses finiteness by the existence, for every problem, of a code of the problem; what an algorithm does with the code is the subject of the goal [`solve_correct`](https://prove2.me/theorems/69578efc-73ff-5df1-93cb-3d81d28d0a4c) and of [`prescribed_correct`](https://prove2.me/theorems/e19a85d3-6483-5675-b8c5-d301559c860a), not of this statement.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri–Lang, OpenAI Math Release preprint, December 11, 2026, https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf, p. 2, §1.1, after Theorem A; Lean statement: OpenAI comparator challenge https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/ComparatorChallenges/EffectiveVojta.lean (result family 383), Apache License 2.0

import Mathlib.Algebra.Category.Grp.AB
import Definitions.hex_a8.hex_3e.Def_VojtaEffective

open CategoryTheory

namespace OAI.NumberTheory.EffectiveVojta.Solvers

attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver

theorem coverage (P : Problem) : ∃ α u, P.Encoded α u := by
  sorry

end OAI.NumberTheory.EffectiveVojta.Solvers
