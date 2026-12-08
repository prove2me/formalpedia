-- Prove2me | Theorems.hex_30.hex_d8.Thm_TCS500_Atlas_TCS7520
-- name    : TCS500.Atlas.TCS7520
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:56:22.526633+00:00
-- url     : https://prove2.me/theorems/30d824fd-5760-577c-bbc9-e9a69e3d953e
-- title:
--   Rota's basis conjecture for matroids (TCS-7520)
-- statement:
--   For every integer $n\ge1$, every finite matroid of rank n, and every n bases $B_1,\ldots,B_n$, can the elements in each $B_i$ be ordered as $b_{i,1},\ldots,b_{i,n}$ so that, for every j, the set $\{b_{1,j},\ldots,b_{n,j}\}$ is also a basis?
--
--   A matroid consists of a finite set E and a collection I of independent subsets. The empty set belongs to I; subsets of independent sets are independent; and if A,B are independent with |A|<|B|, some element of B outside A can be added to A while retaining independence. A basis is a maximal independent subset, and the rank is its size, the same for all bases. Input bases may overlap: occurrences in different rows are separately positioned, but a column must contain n distinct independent elements of E. The target concerns arbitrary finite matroids, not only independence of vectors over a field.
--
--   Prove in Lean that every permitted list of $n$ bases can be ordered so that all columns are bases. A counterexample must specify a finite matroid and a list of bases for which every choice of row orders has a dependent column.
-- source:
--   TCS-7520, Rota's basis conjecture for matroids, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-7520. Richard Montgomery; Lisa Sauermann Asymptotically-tight packing and covering with transversal bases in Rota's basis conjecture, Statement, introduction and abstract. https://arxiv.org/abs/2508.05601. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupD/Extremal.lean (TCS500.Full.D.rota).

import Definitions.hex_1c.hex_7f.Def_TCS500_D_Combinatorics

theorem TCS500.Atlas.TCS7520 :
    TCS500.Full.D.rota := by sorry
