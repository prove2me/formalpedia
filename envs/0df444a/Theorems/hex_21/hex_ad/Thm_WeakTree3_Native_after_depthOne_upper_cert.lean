-- Prove2me | Theorems.hex_21.hex_ad.Thm_WeakTree3_Native_after_depthOne_upper_cert
-- name    : WeakTree3.Native.after_depthOne_upper_cert
-- status  : Open
-- author  : @loader3229
-- created : 2026-12-13T08:45:48.82682+00:00
-- url     : https://prove2.me/theorems/21ada5f6-f9c9-5871-a78d-d827236d65fa
-- title:
--   Native depth-one opening certificate
-- statement:
--   Open certificate for the star-then-depth-one opening branch of the weak tree(3) upper bound.
-- source:
--   https://arxiv.org/abs/2601.19658 ; Dstty/weak-tree3 Lean repository ; Zhiqiu Cao, Zhihu (2026-12-04)

import Std
import Definitions.hex_23.hex_7d.Def_WeakTree3_definitions
import Definitions.hex_86.hex_86.Def_WeakTree3_branches
import Definitions.hex_b0.hex_1f.Def_WeakTree3_native

namespace WeakTree3.Native
theorem after_depthOne_upper_cert (xs : List RootedTree)
    (bad : (starTree :: forkTree 2 0 0 :: xs).Pairwise (fun a b => ¬ Embeds a b))
    (fit : RowCharging.Fits (fun t => t.vertices.length) 6 xs) :
    6+xs.length ≤ 844424930131964 := by sorry
end WeakTree3.Native
