-- Prove2me | Theorems.hex_17.hex_d8.Thm_PeterfalviProblem_ConjPair_nsmul
-- name    : PeterfalviProblem.ConjPair.nsmul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T07:38:22.195656+00:00
-- url     : https://prove2.me/theorems/17d83704-3bbd-5ce3-8fcd-96c745cbe894
-- title:
--   Conj Pair: nsmul
-- statement:
--   Pairs can be multiplied by natural numbers.
--
--   Source: https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/Proof/PairComposition.lean#L201-L207
-- source:
--   https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/Proof/PairComposition.lean#L201-L207

import Definitions.hex_08.hex_06.Def_PeterfalviProblem_Algebra_FrobeniusCyclicModule
import Definitions.hex_a8.hex_fa.Def_PeterfalviProblem_Proof_CommutingSubgroup
import Definitions.hex_18.hex_53.Def_PeterfalviProblem_Proof_PairComposition
set_option autoImplicit false
open PeterfalviProblem
variable {p q : ℕ} [Fact p.Prime] {G : Type*} [Group G]
open PeterfalviProblem.ConjPair
variable {data : Witness p q G} {e : ℕ}

theorem PeterfalviProblem.ConjPair.nsmul {s s' : GaloisField p q} (h : ConjPair data e s s') (k : ℕ) :
    ConjPair data e (k • s) (k • s') := by sorry
