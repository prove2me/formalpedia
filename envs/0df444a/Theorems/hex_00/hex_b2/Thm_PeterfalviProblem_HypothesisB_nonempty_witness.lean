-- Prove2me | Theorems.hex_00.hex_b2.Thm_PeterfalviProblem_HypothesisB_nonempty_witness
-- name    : PeterfalviProblem.HypothesisB.nonempty_witness
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T07:33:40.539012+00:00
-- url     : https://prove2.me/theorems/00b2ed09-5292-4177-8380-a42de40b0c1f
-- title:
--   Hypothesis B: nonempty witness
-- statement:
--   Hypothesis (B), together with the conditions that `q` is prime and `q ∤ p - 1`, gives a
--   witness.
--
--   Source: https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/Basic/Witness.lean#L82-L103
-- source:
--   https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/Basic/Witness.lean#L82-L103

import Definitions.hex_0a.hex_e9.Def_PeterfalviProblem_Basic_FrobeniusGroup
import Definitions.hex_10.hex_42.Def_PeterfalviProblem_Basic_Witness
set_option autoImplicit false
open PeterfalviProblem
open scoped Pointwise
variable {p q : ℕ} [Fact p.Prime] {G : Type*} [Group G]

theorem PeterfalviProblem.HypothesisB.nonempty_witness (hB : HypothesisB p q G) (hq : q.Prime)
    (hA : ¬ q ∣ p - 1) : Nonempty (Witness p q G) := by sorry
