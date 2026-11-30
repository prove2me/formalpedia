-- Prove2me | Theorems.hex_45.hex_ee.Thm_PeterfalviProblem_SkewPair_self_symm
-- name    : PeterfalviProblem.SkewPair.self_symm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T07:37:05.891631+00:00
-- url     : https://prove2.me/theorems/45eed61b-7eed-4179-a007-02fb50e37fe1
-- title:
--   Skew Pair: self symm
-- statement:
--   A closed loop `(A, A; X, Y)` gives `(-A, -A; Y, X)`.
--
--   Source: https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/Proof/SkewCalculus.lean#L108-L112
-- source:
--   https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/Proof/SkewCalculus.lean#L108-L112

import Definitions.hex_18.hex_53.Def_PeterfalviProblem_Proof_PairComposition
import Definitions.hex_11.hex_5d.Def_PeterfalviProblem_Proof_SkewCalculus
set_option autoImplicit false
open PeterfalviProblem
variable {p q : ℕ} [Fact p.Prime] {G : Type*} [Group G]
open PeterfalviProblem.SkewPair
variable {data : Witness p q G} {e : ℕ}

theorem PeterfalviProblem.SkewPair.self_symm {A X Y : GaloisField p q} (h : SkewPair data e A A X Y) :
    SkewPair data e (-A) (-A) Y X := by sorry
