-- Prove2me | Theorems.hex_25.hex_39.Thm_OpenProblems_QEDE018_WindowCount_partitionCount_le
-- name    : OpenProblems.QEDE018.WindowCount.partitionCount_le
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-05T18:30:06.000587+00:00
-- url     : https://prove2.me/theorems/2539f8a8-08de-553b-9edb-4416aac4ca92
-- title:
--   Counting admissible slot partitions
-- statement:
--   Fix $m\ge1$ labels $[m]=\{0,\dots,m-1\}$. A *slot* is a pair $(s,d)$ of a label $s$ and a direction $d\in\{N,E,S,W\}$ (indexed $0,1,2,3$); there are $4m$ slots. A *block family* is a finite set $Q$ of sets of slots; it is a *partition* (`part`) if its blocks are nonempty and every slot lies in exactly one block. Write $\operatorname{singles}(Q)$ for the number of one-slot blocks and $\operatorname{excess}(Q)=\sum_{B\in Q}\max(|B|-2,0)$. For permutations $r,u$ of $[m]$, $\operatorname{dis}(r,u)=\#\{s: u(r(s))\ne r(u(s))\}$; the horizontal pair block of $s$ is $\{(s,E),(r(s),W)\}$ and the vertical one is $\{(s,N),(u(s),S)\}$. A partition $Q$ is *$(D,e)$-admissible* if $\operatorname{singles}(Q)\le4D$, $\operatorname{excess}(Q)=e$, and there are permutations $r,u$ with $\operatorname{dis}(r,u)\le D+2(4D+3e)$ such that every two-slot block of $Q$ is a horizontal pair block of $r$ or a vertical pair block of $u$.
--
--   With $P_m=(m+1)^{2\lfloor\sqrt m\rfloor}$, for all $m\ge1$ and $D,e\ge0$ the number of $(D,e)$-admissible block families on the $4m$ slots is at most
--   $$m!\,P_m\,(8m)^{17D+12e}.$$
--
--   The partitions are encoded by their almost commuting pair and their few exceptional blocks.
-- source:
--   Intermediate result toward the QED-E018 open problem (Random Wang tiles), https://floration.github.io/QED/#QED-E018; mission https://prove2.me/missions/QED-E018%3A_Random_Wang_tiles

import Mathlib
import Definitions.hex_e1.hex_3e.Def_QED_E018
import Definitions.hex_59.hex_76.Def_QEDE018_witness
import Definitions.hex_00.hex_50.Def_QEDE018_window

namespace OpenProblems.QEDE018.WindowCount
open scoped BigOperators
theorem partitionCount_le (m D e : ℕ) (hm : 1 ≤ m) :
    Nat.card {Q : Blocks m // admissible Q D e} ≤
      m.factorial * profileBound m * (8 * m) ^ (17 * D + 12 * e) := by sorry
end OpenProblems.QEDE018.WindowCount
