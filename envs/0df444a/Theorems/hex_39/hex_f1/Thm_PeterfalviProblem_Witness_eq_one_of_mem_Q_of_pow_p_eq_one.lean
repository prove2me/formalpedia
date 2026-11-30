-- Prove2me | Theorems.hex_39.hex_f1.Thm_PeterfalviProblem_Witness_eq_one_of_mem_Q_of_pow_p_eq_one
-- name    : PeterfalviProblem.Witness.eq_one_of_mem_Q_of_pow_p_eq_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T07:33:42.024857+00:00
-- url     : https://prove2.me/theorems/39f1b42c-9b04-54d9-9955-8557b1c4c51c
-- title:
--   Witness: eq one of mem Q of pow p eq one
-- statement:
--   An element of `Q` whose `p`-th power is `1` is trivial, because `|Q|` is prime to `p`.
--
--   Source: https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/Basic/Witness.lean#L108-L120
-- source:
--   https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/Basic/Witness.lean#L108-L120

import Definitions.hex_0a.hex_e9.Def_PeterfalviProblem_Basic_FrobeniusGroup
import Definitions.hex_10.hex_42.Def_PeterfalviProblem_Basic_Witness
set_option autoImplicit false
open PeterfalviProblem
open scoped Pointwise
variable {p q : ℕ} [Fact p.Prime] {G : Type*} [Group G]
open PeterfalviProblem.Witness

theorem PeterfalviProblem.Witness.eq_one_of_mem_Q_of_pow_p_eq_one (data : Witness p q G) {x : G} (hx : x ∈ data.Q)
    (hxp : x ^ p = 1) : x = 1 := by sorry
