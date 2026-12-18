-- Prove2me | Theorems.hex_2d.hex_5a.Thm_SparseWinLose_lemma_8
-- name    : SparseWinLose.lemma_8
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T19:46:24.079605+00:00
-- url     : https://prove2.me/theorems/2d5a7d2a-0a6e-5472-84da-3464ed3b4a57
-- title:
--   Lemma 8: dual simulation of a stage 2 game gives a stage 3 $A'$
-- statement:
--   Let $(A,B)$ be an $n\times m$ stage 2 game whose rows with exactly two 2s are its first $k$ rows, row $i<k$ having its 2s in columns $2i$ and $2i+1$. Then the matrix $A'$ of the dual column simulation satisfies the requirements of a stage 3 game (Definition 6.3): every column has at most four non-zero entries in $\{1,2\}$ with at most one 2, and every row has at most three 1s, or a single 2 and at most one 1.
--
--   Differences from the source:
--   - reading: "A′ satisfies the requirements of a stage 3 game" → the $A$-side of Definition 6.3 holds for $A'$ (`Stage3Side`); reason: the lemma speaks of $A'$ only
--   - reading: §6.2's w.l.o.g. order → hypothesis `TwoTwosFirst k A`; reason: the section's standing assumption
-- source:
--   Batziou, Fearnley, Ghosh and Savani, The Complexity of Sparse Win-Lose Bimatrix Games, arXiv:2602.18380v2, Lemma 8, p. 18 (PDF 20)

import Mathlib
import Definitions.hex_f3.hex_d3.Def_SparseWinLose_GameClasses
import Definitions.hex_8e.hex_3a.Def_SparseWinLose_DualSim

set_option autoImplicit false

namespace SparseWinLose

/-- **Lemma 8** (arXiv:2602.18380v2, Lemma 8, p. 18 (PDF 20)): "If (A, B) is a stage 2 game, then A′
satisfies the requirements of a stage 3 game."

Let `(A, B)` be an `n × m` stage 2 game whose rows with exactly two 2s are its first `k` rows, row
`i < k` having its 2s in columns `2i` and `2i + 1` (§6.2's order). Then the matrix
`A′ = Dual.simA k A` of the dual column simulation satisfies the column and row patterns of
Definition 6.3 (`Stage3Side`).

**Formalization Note** "A′ satisfies the requirements of a stage 3 game" constrains `A′` only. -/
theorem lemma_8 (n m k : ℕ) (A B : Fin n → Fin m → ℝ) (hAB : IsStage2Game A B)
    (hk : Dual.TwoTwosFirst k A) :
    Stage3Side (Dual.simA k A) := by sorry

end SparseWinLose
