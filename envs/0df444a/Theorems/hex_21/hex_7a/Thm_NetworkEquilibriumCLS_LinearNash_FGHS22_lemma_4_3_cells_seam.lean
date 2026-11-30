-- Prove2me | Theorems.hex_21.hex_7a.Thm_NetworkEquilibriumCLS_LinearNash_FGHS22_lemma_4_3_cells_seam
-- name    : NetworkEquilibriumCLS.LinearNash.FGHS22.lemma_4_3_cells_seam
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T12:04:29.533333+00:00
-- url     : https://prove2.me/theorems/217aa23d-e0dc-4c11-a832-1d83ee5f83da
-- title:
--   Lemma 4.3, seam squares: cells crossing a big-square boundary pass the check
-- statement:
--   Let $((S,P),C)$ be a valid abstract instance of Either-Solution(End-of-Line, Iter), with the FGHS22 grid construction on $\{0,\dots,N\}^2$, big squares of side $K$, and $V=2^n$ big squares per side. Consider the small square $[X,X+1]\times[Y,Y+1]$ with $X=b_xK+i$, $Y=b_yK+j$, where $0\le b_x,b_y<V$ and $i,j\ge0$ are local coordinates in the big square $B(b_x+1,b_y+1)$. Assume the small square does not lie in a solution region. Assume moreover that $i+1\le K$ and $j+1\le K$, and that the small square crosses a boundary between two big squares: $i+1=K$ with $b_x+1<V$, or $j+1=K$ with $b_y+1<V$. Then the colour/arrow labels of its four corners pass the position-free check `labCheck`, with the boundary flags $X=0$, $X+1=N$, $Y=0$, $Y+1=N$.
--
--   Here the corners come from two or four adjacent big squares. The statement expresses the consistency of the green and orange paths across the edges of big squares.
-- source:
--   Fearnley, Goldberg, Hollender, Savani, The Complexity of Gradient Descent: CLS = PPAD ∩ PLS, J. ACM 70(1):7 (2022), arXiv:2011.01929, Section 4.1 (construction) and Section 4.3, proof of Lemma 4.3 (p. 42)

import Mathlib
import Definitions.hex_5f.hex_43.Def_NetworkEquilibriumCLS_LinearNash_FGHS22Construction
import Definitions.hex_bc.hex_66.Def_NetworkEquilibriumCLS_LinearNash_FGHS22Check

namespace NetworkEquilibriumCLS.LinearNash.FGHS22
theorem lemma_4_3_cells_seam (I : AbsInst) (hI : I.Valid) (bx by' : ℕ) (hbx : bx < I.V) (hby : by' < I.V)
    (i j : ℤ) (hi0 : 0 ≤ i) (hj0 : 0 ≤ j) (hi : i + 1 ≤ I.K) (hj : j + 1 ≤ I.K)
    (hs : (i + 1 = I.K ∧ bx + 1 < I.V) ∨ (j + 1 = I.K ∧ by' + 1 < I.V))
    (hR : ¬ I.CellInRegion (bx * I.K + i) (by' * I.K + j)) :
    labCheck (I.gridPt (bx * I.K + i) (by' * I.K + j)) (I.gridPt (bx * I.K + i) (by' * I.K + j + 1))
      (I.gridPt (bx * I.K + i + 1) (by' * I.K + j)) (I.gridPt (bx * I.K + i + 1) (by' * I.K + j + 1))
      (decide (bx * I.K + i = 0)) (decide (bx * I.K + i + 1 = I.N)) (decide (by' * I.K + j = 0))
      (decide (by' * I.K + j + 1 = I.N)) = true := by sorry
end NetworkEquilibriumCLS.LinearNash.FGHS22
