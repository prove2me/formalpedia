-- Prove2me | Theorems.hex_04.hex_a7.Thm_PeterfalviProblem_not_commute_conj
-- name    : PeterfalviProblem.not_commute_conj
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T07:31:50.881146+00:00
-- url     : https://prove2.me/theorems/04a77178-bce6-4e3c-879b-fe9418afdaeb
-- title:
--   Peterfalvi Problem: not commute conj
-- statement:
--   **The final contradiction.** For `p = 3`, the element `x` does not commute with `g⁻¹ x g`.
--
--   Suppose it did. By `inv_mul_pow_three_eq_one_of_commute_conj` and `(g x)³ = 1`, the element
--   `c = x⁻¹ g` satisfies `c³ = 1`. But `c ∈ Q` and `|Q|` is prime to `3`, so `c = 1` and `g = x`.
--   This is impossible: `g` normalizes `σ(U)` and `x` does not (`Witness.s_not_normalizes_U`).
--
--   Source: https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/Proof/CubeRelation.lean#L98-L120
-- source:
--   https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/Proof/CubeRelation.lean#L98-L120

import Definitions.hex_10.hex_42.Def_PeterfalviProblem_Basic_Witness
import Definitions.hex_44.hex_b6.Def_PeterfalviProblem_Proof_GroupIdentities
import Definitions.hex_8c.hex_97.Def_PeterfalviProblem_Proof_CubeRelation
set_option autoImplicit false
open PeterfalviProblem
variable {p q : ℕ} [Fact p.Prime] {G : Type*} [Group G]

theorem PeterfalviProblem.not_commute_conj (data : Witness p q G) (hp : p = 3) :
    ¬ Commute data.s ((MulAut.conj data.y data.s)⁻¹ * data.s * MulAut.conj data.y data.s) := by sorry
