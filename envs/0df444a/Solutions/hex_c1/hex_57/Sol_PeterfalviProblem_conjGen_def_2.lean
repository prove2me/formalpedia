-- Prove2me | solution 2 for PeterfalviProblem.conjGen_def
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T04:43:10.266117+00:00
-- url     : https://prove2.me/submissions/6b9b25ce-2df1-40ed-aeb5-20a836375d86

import Mathlib
import Definitions.hex_10.hex_42.Def_PeterfalviProblem_Basic_Witness
import Definitions.hex_44.hex_b6.Def_PeterfalviProblem_Proof_GroupIdentities
import Definitions.hex_8c.hex_97.Def_PeterfalviProblem_Proof_CubeRelation
set_option autoImplicit false
open PeterfalviProblem
variable {p q : ℕ} [Fact p.Prime] {G : Type*} [Group G]
set_option maxHeartbeats 120000
theorem solution (data : Witness p q G) :
    conjGen data = MulAut.conj data.y data.s := by
  try intros
  first | rfl | trivial | assumption | simp | (ext; simp) | ring | omega | norm_num | simp_all
