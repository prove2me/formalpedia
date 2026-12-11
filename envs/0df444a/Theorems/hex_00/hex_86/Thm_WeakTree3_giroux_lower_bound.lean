-- Prove2me | Theorems.hex_00.hex_86.Thm_WeakTree3_giroux_lower_bound
-- name    : WeakTree3.giroux_lower_bound
-- status  : Proved
-- author  : @loader3229
-- created : 2026-12-10T12:59:23.596912+00:00
-- url     : https://prove2.me/theorems/008638a4-5e8e-59cd-a013-fd081e727078
-- title:
--   Milestone 1 - Giroux lower bound: a bad sequence of length $3\cdot2^{48}-8$
-- statement:
--   There exists a bounded bad sequence of rooted trees of length $3\cdot2^{48}-8=844424930131960$: tree $i$ has at most $i+3$ vertices and no earlier tree inf-embeds into a later one. This is Theorem 8 of Giroux (arXiv:2601.19658).
-- source:
--   Mark Giroux, arXiv:2601.19658 (2026), Theorem 8 / Conjecture 10 https://arxiv.org/abs/2601.19658 ; Zhiqiu Cao, Zhihu (2026-12-04) https://zhuanlan.zhihu.com/p/2112118673288839466 ; Dstty/weak-tree3 Lean repository https://github.com/Dstty/weak-tree3

import Std
import Definitions.hex_23.hex_7d.Def_WeakTree3_definitions

namespace WeakTree3

theorem giroux_lower_bound :
    ∃ trees : Fin (3 * 2^48 - 8) → RootedTree, BoundedBad trees := by
  sorry

end WeakTree3
