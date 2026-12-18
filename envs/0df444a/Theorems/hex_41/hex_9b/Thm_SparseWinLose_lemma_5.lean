-- Prove2me | Theorems.hex_41.hex_9b.Thm_SparseWinLose_lemma_5
-- name    : SparseWinLose.lemma_5
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T19:46:20.362485+00:00
-- url     : https://prove2.me/theorems/419bec8b-be93-5137-b286-84f759435503
-- title:
--   Lemma 5: type one simulation of a Definition 5.2 game gives a stage 1 $A'$
-- statement:
--   Let $(A,B)$ be an $n\times n$ game satisfying Definition 5.2 whose columns containing $8$ are its first $k$ columns. Then the matrix $A'$ of the type one single column simulation with $K=8$ satisfies the requirements of a stage 1 game (Definition 6.1): every column has at most three non-zero entries in $\{1,2\}$ with at most one 2, or a single 4 and at most three 1s; every row has at most three 1s, or a single 2 and at most one 1, or exactly two 4s.
--
--   Differences from the source:
--   - reading: "A′ satisfies the requirements of a stage 1 game" → the $A$-side of Definition 6.1 holds for $A'$ (`Stage1Side`); reason: a stage 1 game constrains $A$ and $B^\top$; the lemma speaks of $A'$ only ($B'$ is Lemma 6)
--   - reading: §6.1's input with $K=8$ and its column order → $K=8$ and hypothesis `KColsFirst 8 k A`; reason: the section's standing assumptions
-- source:
--   Batziou, Fearnley, Ghosh and Savani, The Complexity of Sparse Win-Lose Bimatrix Games, arXiv:2602.18380v2, Lemma 5, p. 16 (PDF 18)

import Mathlib
import Definitions.hex_f3.hex_d3.Def_SparseWinLose_GameClasses
import Definitions.hex_6c.hex_05.Def_SparseWinLose_TypeOneSim

set_option autoImplicit false

namespace SparseWinLose

/-- **Lemma 5** (arXiv:2602.18380v2, Lemma 5, p. 16 (PDF 18)): "If (A, B) satisfies Definition 5.2,
then A′ satisfies the requirements of a stage 1 game."

Let `(A, B)` be an `n × n` game of the class of Definition 5.2 whose columns containing `K = 8` are
its first `k` columns (§6.1's order). Then the matrix `A′ = TypeOne.simA 8 k A` of the type one
single column simulation satisfies the column and row patterns of Definition 6.1 (`Stage1Side`).

**Formalization Note** "A′ satisfies the requirements of a stage 1 game" constrains `A′` only, i.e.
the `A`-side of Definition 6.1; `B′` is the subject of Lemma 6. -/
theorem lemma_5 (n k : ℕ) (A B : Fin n → Fin n → ℝ) (hAB : IsReBimatrixGame A B)
    (hk : TypeOne.KColsFirst 8 k A) :
    Stage1Side (TypeOne.simA 8 k A) := by sorry

end SparseWinLose
