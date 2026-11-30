-- Prove2me | solution 1 for PeterfalviProblem.Witness.Q_mul_comm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:47:06.488476+00:00
-- url     : https://prove2.me/submissions/21875de5-6741-4f0e-b647-86e6327d13cd

import Definitions.hex_0a.hex_e9.Def_PeterfalviProblem_Basic_FrobeniusGroup
import Definitions.hex_10.hex_42.Def_PeterfalviProblem_Basic_Witness

set_option autoImplicit false
open PeterfalviProblem
open scoped Pointwise
variable {p q : ℕ} [Fact p.Prime] {G : Type*} [Group G]
open PeterfalviProblem.Witness
namespace PeterfalviProblem.Witness
theorem _root_.solution (data : Witness p q G) {x y : G} (hx : x ∈ data.Q) (hy : y ∈ data.Q) :
    x * y = y * x := by
  have := data.Q_commutative
  exact setLike_mul_comm (s := data.Q) hx hy
end PeterfalviProblem.Witness
