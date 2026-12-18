-- Prove2me | Theorems.hex_41.hex_0b.Thm_SparseWinLose_lemma_7
-- name    : SparseWinLose.lemma_7
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T19:46:14.127437+00:00
-- url     : https://prove2.me/theorems/410b1ea3-776a-59a4-aaa6-d71fe25ea81c
-- title:
--   Lemma 7: type one simulation of a stage 1 game gives a stage 2 $A'$
-- statement:
--   Let $(A,B)$ be an $n\times m$ stage 1 game whose columns containing $4$ are its first $k$ columns. Then the matrix $A'$ of the type one single column simulation with $K=4$ satisfies the requirements of a stage 2 game (Definition 6.2), including its clause that the 2s of a row with exactly two 2s each share a column with exactly one 1.
--
--   Differences from the source:
--   - reading: "A′ satisfies the requirements of a stage 2 game" → the $A$-side of Definition 6.2 holds for $A'$ (`Stage2Side`); reason: the lemma speaks of $A'$ only
--   - reading: §6.1's input with $K=4$ and its column order → $K=4$ and hypothesis `KColsFirst 4 k A`; reason: the section's standing assumptions
-- source:
--   Batziou, Fearnley, Ghosh and Savani, The Complexity of Sparse Win-Lose Bimatrix Games, arXiv:2602.18380v2, Lemma 7, p. 16 (PDF 18)

import Mathlib
import Definitions.hex_f3.hex_d3.Def_SparseWinLose_GameClasses
import Definitions.hex_6c.hex_05.Def_SparseWinLose_TypeOneSim

set_option autoImplicit false

namespace SparseWinLose

/-- **Lemma 7** (arXiv:2602.18380v2, Lemma 7, p. 16 (PDF 18)): "If (A, B) is a stage 1 game, then A′
satisfies the requirements of a stage 2 game."

Let `(A, B)` be an `n × m` stage 1 game whose columns containing `K = 4` are its first `k` columns
(§6.1's order). Then `A′ = TypeOne.simA 4 k A` satisfies the column and row patterns of
Definition 6.2, including its clause on rows with two 2s (`Stage2Side`).

**Formalization Note** "A′ satisfies the requirements of a stage 2 game" constrains `A′` only. -/
theorem lemma_7 (n m k : ℕ) (A B : Fin n → Fin m → ℝ) (hAB : IsStage1Game A B)
    (hk : TypeOne.KColsFirst 4 k A) :
    Stage2Side (TypeOne.simA 4 k A) := by sorry

end SparseWinLose
