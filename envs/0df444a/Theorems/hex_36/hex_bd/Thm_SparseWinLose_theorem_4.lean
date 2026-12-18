-- Prove2me | Theorems.hex_36.hex_bd.Thm_SparseWinLose_theorem_4
-- name    : SparseWinLose.theorem_4
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T19:46:12.014061+00:00
-- url     : https://prove2.me/theorems/36bdfe17-3edd-5e5b-be08-3664f1559bde
-- title:
--   Theorem 4: dual simulation, an $\varepsilon$-WSNE translates back to an $O(n^2\varepsilon)$-WSNE (corrected: no zero row of $B$)
-- statement:
--   There is an absolute constant $C$ such that the following holds. Let $(A,B)$ be an $n\times m$ stage 2 game whose rows with exactly two 2s are its first $k$ rows, row $i<k$ having its 2s in columns $2i$ and $2i+1$, and in which no row of $B$ is all-zero. Let $N=\max(n,m)$, $\varepsilon<1/(600N^2)$, and let $(x^*,y^*)$ be an $\varepsilon$-WSNE of the dual-simulated game $(A',B')$. Then both re-normalizations defining the translated $(x,y)$ are well defined, and $(x,y)$ is a $(CN^2\varepsilon)$-WSNE of $(A,B)$.
--
--   Differences from the source:
--   - correction: no hypothesis on zero rows of $B$ → added premise: every row of $B$ has a non-zero entry; reason: the printed theorem is false: the stage 2 game $A=\begin{psmallmatrix}2&2\\1&0\\0&1\end{psmallmatrix}$, $B=\begin{psmallmatrix}0&0\\1&0\\0&1\end{psmallmatrix}$ ($k=1$) has the exact Nash equilibrium $x^*=e_4$, $y^*=e_0$ of $(A',B')$ (row 4 is the unique best row; row 4 of $B'$ is zero), and $y''=0$. The proofs use that every row of $B'$ has a payoff $\ge1$ (Lemmas 12, 13, 15, 16, PDF 31–33). Excluded: input games with an all-zero row of $B$; no game of the paper's chain has one
--   - reading: §6.2's input (a stage 2 game) and its w.l.o.g. row and column order → hypotheses `IsStage2Game A B` and `TwoTwosFirst k A`; reason: the section's standing assumptions
--   - correction: $x'_i=x^*_{4k+(i-k)}$ → $x'_i=x^*_{4k+i}$; reason: the next sentence says $x$ re-normalizes $x^*$ on $RB_e=\{4k,\dots,4k+n-1\}$ (PDF 19), as $x^*_{2k+i}$ in §6.1
--   - correction: Appendix C: "column 5k + i is the 2k + ith column of A" for "each row i ≥ k" → column $j\ge2k$ of $A$ and $B$ is copied to column $5k+(j-2k)$; reason: index typo; the displayed $A'$, $B'$ (PDF 19) end with the blocks $A_{2k,\dots}$, $B_{2k,\dots}$
--   - reading: $n$, "the column length of $A$", in $\varepsilon<1/(c\,n^2)$ and $O(n^2\varepsilon)$ → $N=\max(n,m)$ for an $n\times m$ matrix $A$; reason: the proofs bound the numbers of rows and columns of $A'$ by a multiple of $n$, so $n$ bounds both dimensions; for square inputs $N=n$
--   - reading: "(x, y) is an O(n²·ε)-WSNE" → $\exists C$, quantified before all games and $\varepsilon$, with $(x,y)$ a $(C N^2\varepsilon)$-WSNE; reason: the $O(\cdot)$ constant is absolute (independent of the game, $n$, $\varepsilon$)
--   - encoding: "x and y are well-defined" → the sums of $x'$ and $y'$ (resp. $y''$) are positive; reason: re-normalization requires a non-zero sum; the entries are nonnegative
-- source:
--   Batziou, Fearnley, Ghosh and Savani, The Complexity of Sparse Win-Lose Bimatrix Games, arXiv:2602.18380v2, Theorem 4, p. 18 (PDF 20)

import Mathlib
import Definitions.hex_0c.hex_83.Def_SparseWinLose_BimatrixEquilibria
import Definitions.hex_f3.hex_d3.Def_SparseWinLose_GameClasses
import Definitions.hex_8e.hex_3a.Def_SparseWinLose_DualSim

set_option autoImplicit false

namespace SparseWinLose

open scoped BigOperators

/-- **Theorem 4** (arXiv:2602.18380v2, Theorem 4, p. 18 (PDF 20)), corrected: "If ε < 1/(600n²) and
(x*, y*) is an ε-WSNE of (A′, B′), then both x and y are well defined, and (x, y) is an O(n²·ε)-WSNE
of (A, B)."

There is an absolute constant `C` such that: let `(A, B)` be a stage 2 game (the input of the dual
column simulation, §6.2, p. 16 (PDF 18)) whose rows with exactly two 2s are its first `k` rows, row
`i < k` having its 2s in columns `2i` and `2i + 1`, and in which **no row of `B` is all-zero**; let
`N = max n m`, `ε < 1/(600 N²)` and `(x*, y*)` an ε-WSNE of `(A′, B′) = (Dual.simA k A,
Dual.simB k B)`. Then both re-normalizations are well defined and the translated `(x, y)` is a
`(C N² ε)`-WSNE of `(A, B)`.

**Formalization Note**
* Correction (added premise): without it the theorem is false. The stage 2 game
  `A = [[2,2],[1,0],[0,1]]`, `B = [[0,0],[1,0],[0,1]]` (`k = 1`) has the exact Nash equilibrium
  `x* = e_4`, `y* = e_0` of `(A′, B′)` (row 4 is the unique best row, payoff 2; row 4 of `B′` is
  zero), and `y′_0 = y*_1 = 0`, `y′_1 = y*_2 = 0`, so `y″ = 0`. The proof uses that every row of `B′`
  has a payoff `≥ 1` (Appendix F).
* Correction (typo) in `x′`: printed `x*_{4k+(i−k)}`, used `x*_{4k+i}` (see `Dual.transXpre`).
* Reading: `n` is read as `N = max n m`; "O(n²·ε)" is `∃ C` absolute (the proof gives 1200,
  p. 39 (PDF 41)), quantified before the games. -/
theorem theorem_4 :
    ∃ C : ℝ, ∀ (n m k : ℕ) (A B : Fin n → Fin m → ℝ) (ε : ℝ)
      (xs : Fin (4 * k + n) → ℝ) (ys : Fin (5 * k + (m - 2 * k)) → ℝ),
      IsStage2Game A B →
      Dual.TwoTwosFirst k A →
      (∀ i, ∃ j, B i j ≠ 0) →
      ε < 1 / (600 * ((max n m : ℕ) : ℝ) ^ 2) →
      IsEpsWSNE ε (Dual.simA k A) (Dual.simB k B) xs ys →
      0 < ∑ i, Dual.transXpre k xs i ∧ 0 < ∑ j, Dual.transYpre ε k ys j ∧
        IsEpsWSNE (C * ((max n m : ℕ) : ℝ) ^ 2 * ε) A B (Dual.transX k xs)
          (Dual.transY ε k ys) := by sorry

end SparseWinLose
