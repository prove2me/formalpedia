-- Prove2me | Theorems.hex_27.hex_be.Thm_WeakTree3_PartitionOpening_chain_length_le
-- name    : WeakTree3.PartitionOpening.chain_length_le
-- status  : Proved
-- author  : @loader3229
-- created : 2026-12-11T16:30:03.745785+00:00
-- url     : https://prove2.me/theorems/27be8007-a21d-5966-8576-67bfb42cc11d
-- title:
--   Chain-opening budget bound
-- statement:
--   For a bad sequence of rooted trees beginning with the 3-chain and with a per-index vertex budget, the total length is at most 10^14.
-- source:
--   https://arxiv.org/abs/2601.19658 ; Dstty/weak-tree3 Lean repository ; Zhiqiu Cao, Zhihu (2026-12-04)

import Std
import Definitions.hex_23.hex_7d.Def_WeakTree3_definitions
import Definitions.hex_86.hex_86.Def_WeakTree3_branches

namespace WeakTree3.PartitionOpening
theorem chain_length_le (ts : List RootedTree)
    (fit : RowCharging.Fits (fun t : RootedTree => t.vertices.length) 5 ts)
    (bad : (chainTree 3 :: ts).Pairwise (fun p q => ¬ Embeds p q)) :
    (chainTree 3 :: ts).length ≤ 100000000000000 := by sorry
end WeakTree3.PartitionOpening
