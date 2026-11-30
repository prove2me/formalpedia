-- Prove2me | solution 1 for PeterfalviProblem.unitElt_pow
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:31:46.961909+00:00
-- url     : https://prove2.me/submissions/ba23ddff-d573-4ec6-ae4b-2744378479e2

import Definitions.hex_8c.hex_97.Def_PeterfalviProblem_Proof_CubeRelation
import Definitions.hex_11.hex_00.Def_PeterfalviProblem_Proof_FieldLayers

set_option autoImplicit false
open PeterfalviProblem
variable {p q : ℕ} [Fact p.Prime] {G : Type*} [Group G]
namespace PeterfalviProblem
theorem _root_.solution (data : Witness p q G) (u : normOneUnits p q) (k : ℕ) :
    unitElt data u ^ k = unitElt data (u ^ k) := by
  rw [unitElt, unitElt, ← map_pow, ← map_pow]
end PeterfalviProblem
