-- Prove2me | solution 1 for PeterfalviProblem.conjGen_def
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:30:37.720041+00:00
-- url     : https://prove2.me/submissions/9af2e528-6819-419b-b0d5-c20c63cef437

import Definitions.hex_10.hex_42.Def_PeterfalviProblem_Basic_Witness
import Definitions.hex_44.hex_b6.Def_PeterfalviProblem_Proof_GroupIdentities
import Definitions.hex_8c.hex_97.Def_PeterfalviProblem_Proof_CubeRelation

set_option autoImplicit false
open PeterfalviProblem
variable {p q : ℕ} [Fact p.Prime] {G : Type*} [Group G]
namespace PeterfalviProblem
theorem _root_.solution (data : Witness p q G) :
    conjGen data = MulAut.conj data.y data.s := rfl
end PeterfalviProblem
