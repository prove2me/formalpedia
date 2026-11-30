-- Prove2me | Theorems.hex_33.hex_71.Thm_PeterfalviProblem_ConjPair_add
-- name    : PeterfalviProblem.ConjPair.add
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T07:35:00.707782+00:00
-- url     : https://prove2.me/theorems/3371966a-4c49-4754-a1fd-2c5730379a7e
-- title:
--   Conj Pair: add
-- statement:
--   Pairs can be added, because the layer `b` and conjugation are homomorphisms.
--
--   Source: https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/Proof/PairComposition.lean#L173-L178
-- source:
--   https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/Proof/PairComposition.lean#L173-L178

import Definitions.hex_08.hex_06.Def_PeterfalviProblem_Algebra_FrobeniusCyclicModule
import Definitions.hex_a8.hex_fa.Def_PeterfalviProblem_Proof_CommutingSubgroup
import Definitions.hex_18.hex_53.Def_PeterfalviProblem_Proof_PairComposition
set_option autoImplicit false
open PeterfalviProblem
variable {p q : ℕ} [Fact p.Prime] {G : Type*} [Group G]
open PeterfalviProblem.ConjPair
variable {data : Witness p q G} {e : ℕ}

theorem PeterfalviProblem.ConjPair.add {s₁ s₁' s₂ s₂' : GaloisField p q} (h₁ : ConjPair data e s₁ s₁')
    (h₂ : ConjPair data e s₂ s₂') : ConjPair data e (s₁ + s₂) (s₁' + s₂') := by sorry
