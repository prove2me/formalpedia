-- Prove2me | solution 1 for PeterfalviProblem.q_odd
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:34:05.228972+00:00
-- url     : https://prove2.me/submissions/5f3120bc-3b23-43a4-a0bc-33a63f2b3918

import Definitions.hex_10.hex_42.Def_PeterfalviProblem_Basic_Witness
import Definitions.hex_44.hex_b6.Def_PeterfalviProblem_Proof_GroupIdentities
import Definitions.hex_8c.hex_97.Def_PeterfalviProblem_Proof_CubeRelation

set_option autoImplicit false
open PeterfalviProblem
variable {p q : ℕ} [Fact p.Prime] {G : Type*} [Group G]
namespace PeterfalviProblem
theorem _root_.solution (data : Witness p q G) (hp : p = 3) : Odd q := by
  subst hp
  exact data.q_prime.odd_of_ne_two fun h => data.q_not_dvd (by subst h; decide)
end PeterfalviProblem
