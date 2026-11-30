-- Prove2me | Theorems.hex_2c.hex_2f.Thm_PeterfalviProblem_false_of_odd_cube_exponent
-- name    : PeterfalviProblem.false_of_odd_cube_exponent
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T07:43:39.024963+00:00
-- url     : https://prove2.me/theorems/2c2f3c2f-2433-57bd-b712-c01c2f2f89f1
-- title:
--   Peterfalvi Problem: false of odd cube exponent
-- statement:
--   **The case `q ≠ 3`.** Let `e` be odd, with `z^{e³} = z` for all `z` and `g w = wᵉ g` for
--   all `w ∈ σ(U)`. Then we reach a contradiction.
--
--   The Paley set has at least `(3^q - 3)/4 ≥ 60` points, so four distinct Paley points exist. A
--   collision is impossible by `false_of_collisionPair`. Without collisions, the master formula holds
--   (`exists_masterFormula_of_no_collision`), and each of its four branches gives a
--   contradiction.
--
--   Source: https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/Proof/Endgame.lean#L589-L708
-- source:
--   https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/Proof/Endgame.lean#L589-L708

import Definitions.hex_21.hex_be.Def_PeterfalviProblem_Proof_Exponent
import Definitions.hex_7c.hex_af.Def_PeterfalviProblem_Proof_FrobeniusPower
import Definitions.hex_89.hex_58.Def_PeterfalviProblem_Proof_MasterFormula
import Definitions.hex_27.hex_16.Def_PeterfalviProblem_Proof_Endgame
set_option autoImplicit false
open PeterfalviProblem
variable {p q : ℕ} [Fact p.Prime] {G : Type*} [Group G]

theorem PeterfalviProblem.false_of_odd_cube_exponent (data : Witness p q G) (hp : p = 3)
    (hqprime : q.Prime) (hq3 : q ≠ 3) (hqodd : Odd q) {e : ℕ} (he : Odd e)
    (hcube : ∀ z : GaloisField p q, z ^ (e * e * e) = z)
    (hexp : ∀ w ∈ data.U, conjGen data * w = w ^ e * conjGen data) : False := by sorry
