-- Prove2me | Theorems.hex_3f.hex_41.Thm_SparseWinLose_lemma_10
-- name    : SparseWinLose.lemma_10
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T19:46:47.345602+00:00
-- url     : https://prove2.me/theorems/3f41c508-9de3-57e8-8569-671fe12ed1d6
-- title:
--   Lemma 10: type two simulation, every row and column of $A'$ has at most three 1s
-- statement:
--   Let $(A,B)$ be an $n\times m$ stage 3 game whose non-simple columns (not "at most three 1s and no 2s") are its first $k$ columns. Then every row and every column of the matrix $A'$ of the type two single column simulation contains at most three 1s.
--
--   Differences from the source:
--   - reading: the section's input (a stage 3 game) and its w.l.o.g. column order → hypotheses `IsStage3Game A B` and `NonSimpleFirst k A`; reason: §6.3's standing assumptions; Lemma 10 is stated about this $A'$
--   - reading: enc's order among equal 1s → the 1s of a column in increasing row order; reason: the displays (PDF 21) fix only the multiset
-- source:
--   Batziou, Fearnley, Ghosh and Savani, The Complexity of Sparse Win-Lose Bimatrix Games, arXiv:2602.18380v2, Lemma 10, p. 19 (PDF 21)

import Mathlib
import Definitions.hex_60.hex_cc.Def_SparseWinLose_Sparsity
import Definitions.hex_f3.hex_d3.Def_SparseWinLose_GameClasses
import Definitions.hex_39.hex_1d.Def_SparseWinLose_TypeTwoSim

set_option autoImplicit false

namespace SparseWinLose

/-- **Lemma 10** (arXiv:2602.18380v2, Lemma 10, p. 19 (PDF 21)): "Each row and column of A′ contains
at most three 1s."

Let `(A, B)` be an `n × m` stage 3 game (the input of §6.3) whose non-simple columns ("not at most
three 1s and no 2s") are its first `k` columns. Then every row and every column of the matrix
`A′ = TypeTwo.simA k A` of the type two single column simulation contains at most three 1s.

**Formalization Note** The section's standing input (a stage 3 game, ordered) is a binder. -/
theorem lemma_10 (n m k : ℕ) (A B : Fin n → Fin m → ℝ) (hAB : IsStage3Game A B)
    (hk : TypeTwo.NonSimpleFirst k A) :
    (∀ r, cnt (TypeTwo.simA k A r) {1} ≤ 3) ∧
      ∀ c, cnt (fun r => TypeTwo.simA k A r c) {1} ≤ 3 := by sorry

end SparseWinLose
