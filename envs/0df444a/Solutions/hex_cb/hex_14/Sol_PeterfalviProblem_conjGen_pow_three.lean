-- Prove2me | solution 1 for PeterfalviProblem.conjGen_pow_three
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:47:51.27941+00:00
-- url     : https://prove2.me/submissions/f3e1f261-2523-4146-9d03-a7aed247c392

import Definitions.hex_10.hex_42.Def_PeterfalviProblem_Basic_Witness
import Definitions.hex_44.hex_b6.Def_PeterfalviProblem_Proof_GroupIdentities
import Definitions.hex_8c.hex_97.Def_PeterfalviProblem_Proof_CubeRelation
import Theorems.hex_15.hex_ba.Thm_PeterfalviProblem_s_pow_three
import Theorems.hex_c1.hex_57.Thm_PeterfalviProblem_conjGen_def
import Theorems.hex_04.hex_a8.Thm_PeterfalviProblem_normOneMulAction_apply
attribute [local simp] PeterfalviProblem.normOneMulAction_apply


attribute [local simp] PeterfalviProblem.conjGen_def

set_option autoImplicit false
open PeterfalviProblem
variable {p q : ℕ} [Fact p.Prime] {G : Type*} [Group G]
namespace PeterfalviProblem
theorem _root_.solution (data : Witness p q G) (hp : p = 3) :
    conjGen data ^ 3 = 1 := by
  rw [conjGen_def, ← map_pow, s_pow_three data hp, map_one]
end PeterfalviProblem
