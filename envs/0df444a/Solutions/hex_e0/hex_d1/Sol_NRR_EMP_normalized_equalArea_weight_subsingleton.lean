-- Prove2me | solution 1 for NRR.EMP.normalized_equalArea_weight_subsingleton
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T10:36:02.376664+00:00
-- url     : https://prove2.me/submissions/67bdb444-cb6f-49ca-9089-9904f10a3b08

import Mathlib
import Definitions.hex_34.hex_a3.Def_NRR_ConvexBody
import Definitions.hex_a3.hex_b8.Def_NRR_EMP_EqualAreaWeights
import Definitions.hex_c0.hex_1b.Def_NRR_EMP_EqualAreaWeightsUniqueness
import Definitions.hex_d9.hex_19.Def_NRR_EMP_NormalizedWeights
import Definitions.hex_5b.hex_c0.Def_NRR_EMP_NormalizedWeightSelection
import Theorems.hex_d1.hex_71.Thm_NRR_ConvexSubbody_ext
import Theorems.hex_ed.hex_36.Thm_NRR_EMP_NormalizedWeightSpace_ext
import Theorems.hex_f3.hex_99.Thm_NRR_EMP_equalArea_weights_unique_normalized
import Theorems.hex_01.hex_70.Thm_NRR_Geometry_ConvexBody_ext
import Theorems.hex_3d.hex_a1.Thm_SphereOddDegree_RP_hom_ext
attribute [local ext] NRR.ConvexSubbody.ext
attribute [local ext] NRR.EMP.NormalizedWeightSpace.ext
attribute [local ext] NRR.Geometry.ConvexBody.ext
attribute [local ext] SphereOddDegree.RP.hom_ext



set_option autoImplicit true
open NRR NRR.Geometry NRR.Geometry.ConvexBody
open NRR
variable {n : ℕ}
namespace NRR
namespace EMP
theorem _root_.solution
    (K : Geometry.ConvexBody Plane) (s : Fin n → Plane)
    (hn : 0 < n) (hs : Function.Injective s) :
    Subsingleton (EMP.NormalizedEqualAreaWeight K s) := by
  refine ⟨fun a b => ?_⟩
  obtain ⟨wa, hwa, hna⟩ := a
  obtain ⟨wb, hwb, hnb⟩ := b
  exact Subtype.ext (EMP.equalArea_weights_unique_normalized K s hn hs hwa hwb hna hnb)
end EMP
end NRR
