-- Prove2me | Theorems.hex_26.hex_ce.Thm_PeterfalviProblem_ConjPair_sum
-- name    : PeterfalviProblem.ConjPair.sum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T07:38:19.899802+00:00
-- url     : https://prove2.me/theorems/26ced207-a394-43b8-9848-4c0c56c2296a
-- title:
--   Conj Pair: sum
-- statement:
--   Finite sums of pairs are pairs.
--
--   Source: https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/Proof/PairComposition.lean#L210-L219
-- source:
--   https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/Proof/PairComposition.lean#L210-L219

import Definitions.hex_08.hex_06.Def_PeterfalviProblem_Algebra_FrobeniusCyclicModule
import Definitions.hex_a8.hex_fa.Def_PeterfalviProblem_Proof_CommutingSubgroup
import Definitions.hex_18.hex_53.Def_PeterfalviProblem_Proof_PairComposition
set_option autoImplicit false
open PeterfalviProblem
variable {p q : ℕ} [Fact p.Prime] {G : Type*} [Group G]
open PeterfalviProblem.ConjPair
variable {data : Witness p q G} {e : ℕ}

theorem PeterfalviProblem.ConjPair.sum {ι : Type*} (f g : ι → GaloisField p q) (T : Finset ι)
    (h : ∀ i ∈ T, ConjPair data e (f i) (g i)) :
    ConjPair data e (∑ i ∈ T, f i) (∑ i ∈ T, g i) := by sorry
