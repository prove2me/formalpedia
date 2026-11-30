-- Prove2me | Theorems.hex_19.hex_a1.Thm_PeterfalviProblem_CollisionPair_frobenius_iterate
-- name    : PeterfalviProblem.CollisionPair.frobenius_iterate
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T07:38:22.160888+00:00
-- url     : https://prove2.me/theorems/19a1f852-d9ac-4e50-8f3a-1b43e2216744
-- title:
--   Collision Pair: frobenius iterate
-- statement:
--   The same for `a ↦ a^{pʲ}`.
--
--   Source: https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/Proof/PairComposition.lean#L121-L128
-- source:
--   https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/Proof/PairComposition.lean#L121-L128

import Definitions.hex_08.hex_06.Def_PeterfalviProblem_Algebra_FrobeniusCyclicModule
import Definitions.hex_a8.hex_fa.Def_PeterfalviProblem_Proof_CommutingSubgroup
import Definitions.hex_18.hex_53.Def_PeterfalviProblem_Proof_PairComposition
set_option autoImplicit false
open PeterfalviProblem
variable {p q : ℕ} [Fact p.Prime] {G : Type*} [Group G]

theorem PeterfalviProblem.CollisionPair.frobenius_iterate {e : ℕ} {S S' : GaloisField p q}
    (h : CollisionPair p q e S S') (j : ℕ) :
    CollisionPair p q e (S ^ p ^ j) (S' ^ p ^ j) := by sorry
