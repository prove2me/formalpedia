-- Prove2me | solution 1 for NRR.EMP.VariableBody.isClosed_isNormalizedEqualAreaWeight
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T10:40:42.403007+00:00
-- url     : https://prove2.me/submissions/79665386-d440-41b4-9fcb-5249083cf269

import Mathlib
import Definitions.hex_fb.hex_f3.Def_NRR_EMP_VariableBody_AreaVector
import Definitions.hex_cd.hex_c9.Def_NRR_EMP_VariableBody_EqualAreaRelation
import Theorems.hex_ea.hex_54.Thm_NRR_EMP_VariableBody_isClosed_isEqualAreaWeight
import Theorems.hex_d1.hex_71.Thm_NRR_ConvexSubbody_ext
import Theorems.hex_ed.hex_36.Thm_NRR_EMP_NormalizedWeightSpace_ext
import Theorems.hex_01.hex_70.Thm_NRR_Geometry_ConvexBody_ext
import Theorems.hex_3d.hex_a1.Thm_SphereOddDegree_RP_hom_ext
attribute [local ext] NRR.ConvexSubbody.ext
attribute [local ext] NRR.EMP.NormalizedWeightSpace.ext
attribute [local ext] NRR.Geometry.ConvexBody.ext
attribute [local ext] SphereOddDegree.RP.hom_ext



set_option autoImplicit true
open NRR NRR.Geometry NRR.Geometry.ConvexBody
open NRR NRR.EMP NRR.EMP.VariableBody
variable {K : Geometry.ConvexBody Plane} {A : ℝ} {n : ℕ}
namespace NRR.EMP.VariableBody
theorem _root_.solution
    (hA : 0 < A) :
    IsClosed {
      z : BodySpace K A × Config n × (Fin n → ℝ) |
        IsNormalizedEqualAreaWeight hA z.1 z.2.1 z.2.2
    } := by
  have hset :
      {z : BodySpace K A × Config n × (Fin n → ℝ) |
          IsNormalizedEqualAreaWeight hA z.1 z.2.1 z.2.2}
        = {z | IsEqualAreaWeight hA z.1 z.2.1 z.2.2}
            ∩ {z | EMP.WeightNormalized z.2.2} := by
    ext z; exact Iff.rfl
  rw [hset]
  refine (isClosed_isEqualAreaWeight hA).inter ?_
  have hsum :
      Continuous fun z : BodySpace K A × Config n × (Fin n → ℝ) => ∑ i, z.2.2 i :=
    continuous_finsetSum _
      (fun i _ => (continuous_apply i).comp (continuous_snd.comp continuous_snd))
  exact isClosed_eq hsum continuous_const
end NRR.EMP.VariableBody
