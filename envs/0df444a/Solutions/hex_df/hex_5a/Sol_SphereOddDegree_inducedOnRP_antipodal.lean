-- Prove2me | solution 1 for SphereOddDegree.inducedOnRP_antipodal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T00:48:55.073839+00:00
-- url     : https://prove2.me/submissions/b2c941b8-0840-46f6-b20f-d7cc0f62aa4f

import Definitions.hex_e1.hex_4e.Def_NRR_OddSphereDegree_Antipodal
import Definitions.hex_28.hex_81.Def_NRR_OddSphereDegree_RealProjectiveSpace
import Theorems.hex_9c.hex_9d.Thm_SphereOddDegree_proj_antipodal
import Theorems.hex_14.hex_35.Thm_SphereOddDegree_inducedOnRP_unique
import Theorems.hex_a1.hex_51.Thm_SphereOddDegree_antipodalHomeomorph_apply
import Theorems.hex_a4.hex_29.Thm_SphereOddDegree_antipodalHomeomorph_symm
import Theorems.hex_3e.hex_37.Thm_SphereOddDegree_antipodal_comp_antipodal
import Theorems.hex_55.hex_81.Thm_SphereOddDegree_isOddMap_antipodal
attribute [local simp] SphereOddDegree.antipodalHomeomorph_apply
attribute [local simp] SphereOddDegree.antipodalHomeomorph_symm
attribute [local simp] SphereOddDegree.antipodal_comp_antipodal


attribute [local simp] SphereOddDegree.proj_antipodal

set_option autoImplicit true
noncomputable section
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution (n : ℕ) :
    inducedOnRP (antipodal n) (isOddMap_antipodal n) = ContinuousMap.id (RP n) := by
  symm
  apply inducedOnRP_unique (isOddMap_antipodal n)
  intro x
  exact (proj_antipodal x).symm
end SphereOddDegree
