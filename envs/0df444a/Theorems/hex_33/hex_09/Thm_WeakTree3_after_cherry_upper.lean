-- Prove2me | Theorems.hex_33.hex_09.Thm_WeakTree3_after_cherry_upper
-- name    : WeakTree3.after_cherry_upper
-- status  : Open
-- author  : @loader3229
-- created : 2026-12-11T16:30:03.714228+00:00
-- url     : https://prove2.me/theorems/3309d62b-986e-532b-84a7-a1ab935be31d
-- title:
--   Star-then-cherry upper bound
-- statement:
--   For a bad sequence opened by a star then forkTree 1 1 0 under the row budget, 6 plus the tail length is at most 37984690765824.
-- source:
--   https://arxiv.org/abs/2601.19658 ; Dstty/weak-tree3 Lean repository ; Zhiqiu Cao, Zhihu (2026-12-04)

import Std
import Definitions.hex_23.hex_7d.Def_WeakTree3_definitions
import Definitions.hex_86.hex_86.Def_WeakTree3_branches

namespace WeakTree3
theorem after_cherry_upper (xs : List RootedTree)
    (hbad : (starTree :: forkTree 1 1 0 :: xs).Pairwise (fun s t => ¬ Embeds s t))
    (hfit : RowCharging.Fits (fun t : RootedTree => t.vertices.length) 6 xs) :
    6 + xs.length ≤ 37984690765824 := by sorry
end WeakTree3
