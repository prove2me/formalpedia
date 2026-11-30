-- Prove2me | solution 1 for PeterfalviProblem.fieldHom_range
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:34:14.443814+00:00
-- url     : https://prove2.me/submissions/ceb77466-7192-4ed5-8ff1-a6338e0f0cf1

import Definitions.hex_10.hex_42.Def_PeterfalviProblem_Basic_Witness
import Definitions.hex_44.hex_b6.Def_PeterfalviProblem_Proof_GroupIdentities
import Definitions.hex_8c.hex_97.Def_PeterfalviProblem_Proof_CubeRelation

set_option autoImplicit false
open PeterfalviProblem
variable {p q : ℕ} [Fact p.Prime] {G : Type*} [Group G]
namespace PeterfalviProblem
theorem _root_.solution (data : Witness p q G) :
    (fieldHom data).range = data.P := by
  rw [← data.sigma_P_eq_P, normOneFrobeniusKernel, fieldHom, MonoidHom.range_comp]
end PeterfalviProblem
