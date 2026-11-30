-- Prove2me | Theorems.hex_1f.hex_2b.Thm_NetworkEquilibriumCLS_LinearNash_FGHS22_lemma_4_3_cells
-- name    : NetworkEquilibriumCLS.LinearNash.FGHS22.lemma_4_3_cells
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T12:04:08.112564+00:00
-- url     : https://prove2.me/theorems/1f2b1517-c622-55e4-ae0d-f11400a80f2d
-- title:
--   Every small square outside the solution regions passes the label check
-- statement:
--   Let $((S,P),C)$ be a valid abstract instance of Either-Solution(End-of-Line, Iter), and consider the FGHS22 grid construction on $\{0,\dots,N\}^2$. Let $[X,X+1]\times[Y,Y+1]$, with $0\le X,Y$ and $X+1,Y+1\le N$, be a small square that does not lie in a solution region.
--
--   Then the colour/arrow labels of its four corners pass the position-free check `labCheck`, with boundary flags $X=0$, $X+1=N$, $Y=0$, $Y+1=N$.
--
--   This is the combinatorial half of Lemma 4.3: every small square that can arise away from the ends of End-of-Line lines and away from Iter solutions is one of the finitely many verified square types, including squares at template seams, labyrinth seams and the domain boundary.
-- source:
--   Fearnley, Goldberg, Hollender, Savani, The Complexity of Gradient Descent: CLS = PPAD ∩ PLS, J. ACM 70(1):7 (2022), arXiv:2011.01929, Section 4.3, proof of Lemma 4.3 (p. 42: reduction to finitely many squares), with the construction of Section 4.1

import Mathlib
import Definitions.hex_5f.hex_43.Def_NetworkEquilibriumCLS_LinearNash_FGHS22Construction
import Definitions.hex_bc.hex_66.Def_NetworkEquilibriumCLS_LinearNash_FGHS22Check

namespace NetworkEquilibriumCLS.LinearNash.FGHS22
theorem lemma_4_3_cells (I : AbsInst) (hI : I.Valid) (X Y : ℤ) (hX0 : 0 ≤ X) (hXN : X + 1 ≤ I.N)
    (hY0 : 0 ≤ Y) (hYN : Y + 1 ≤ I.N) (hR : ¬ I.CellInRegion X Y) :
    labCheck (I.gridPt X Y) (I.gridPt X (Y + 1)) (I.gridPt (X + 1) Y) (I.gridPt (X + 1) (Y + 1))
      (decide (X = 0)) (decide (X + 1 = I.N)) (decide (Y = 0)) (decide (Y + 1 = I.N)) = true := by sorry
end NetworkEquilibriumCLS.LinearNash.FGHS22
