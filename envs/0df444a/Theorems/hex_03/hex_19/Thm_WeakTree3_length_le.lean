-- Prove2me | Theorems.hex_03.hex_19.Thm_WeakTree3_length_le
-- name    : WeakTree3.length_le
-- status  : Proved
-- author  : @loader3229
-- created : 2026-12-11T16:30:02.6914+00:00
-- url     : https://prove2.me/theorems/03195419-79c3-55d4-937c-587398fd7c75
-- title:
--   Broom-opening budget bound
-- statement:
--   For a bad sequence beginning with the broom tree (forkTree 0 1 0) under the row budget, the total length is at most 92.
-- source:
--   https://arxiv.org/abs/2601.19658 ; Dstty/weak-tree3 Lean repository ; Zhiqiu Cao, Zhihu (2026-12-04)

import Std
import Definitions.hex_23.hex_7d.Def_WeakTree3_definitions
import Definitions.hex_86.hex_86.Def_WeakTree3_branches

namespace WeakTree3
theorem length_le (ts : List RootedTree)
    (fit : RowCharging.Fits (fun t : RootedTree => t.vertices.length) 5 ts)
    (bad : (forkTree 0 1 0 :: ts).Pairwise (fun p q => ¬ Embeds p q)) :
    (forkTree 0 1 0 :: ts).length ≤ 92 := by sorry
end WeakTree3
