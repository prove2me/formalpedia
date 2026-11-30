-- Prove2me | solution 1 for NRR.PrimeConfigurationModel.isCompact_projectedAllChildrenZeroSet
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:33:26.849597+00:00
-- url     : https://prove2.me/submissions/2fca5701-7137-4ef3-8dd5-8f7f3b74e327

import Definitions.hex_a0.hex_52.Def_NRR_PrimeRefinement_SeparatorCertificate
import Definitions.hex_c5.hex_8b.Def_NRR_Multivalued_Separator_Complement
import Definitions.hex_3d.hex_07.Def_NRR_PrimeRefinement_ProjectedZeroSet
import Theorems.hex_83.hex_8f.Thm_NRR_PrimeConfigurationModel_isCompact_allChildrenZeroSet
import Theorems.hex_d1.hex_71.Thm_NRR_ConvexSubbody_ext
import Theorems.hex_ed.hex_36.Thm_NRR_EMP_NormalizedWeightSpace_ext
import Theorems.hex_e9.hex_14.Thm_NRR_EMP_VariableBody_WeightBox_ext
import Theorems.hex_01.hex_70.Thm_NRR_Geometry_ConvexBody_ext
import Theorems.hex_24.hex_3e.Thm_NRR_IsPrimeEquivariant_comp
import Theorems.hex_54.hex_83.Thm_NRR_NiceMV_ext
import Theorems.hex_3d.hex_a1.Thm_SphereOddDegree_RP_hom_ext
attribute [local ext] NRR.ConvexSubbody.ext
attribute [local ext] NRR.EMP.NormalizedWeightSpace.ext
attribute [local ext] NRR.EMP.VariableBody.WeightBox.ext
attribute [local ext] NRR.Geometry.ConvexBody.ext
attribute [local ext] NRR.NiceMV.ext
attribute [local ext] SphereOddDegree.RP.hom_ext



set_option autoImplicit true
open NRR
open Geometry
variable {p : ℕ} {hp : Nat.Prime p}
variable {K : Geometry.ConvexBody Plane} {A : ℝ}
open NRR.PrimeConfigurationModel
namespace NRR.PrimeConfigurationModel
theorem _root_.solution
    (M : PrimeConfigurationModel hp)
    (hA : 0 < A)
    (φ : NiceMV (BodySpace K (A / (p : ℝ)))) :
    IsCompact (M.projectedAllChildrenZeroSet hA φ) := by
  let q : ((BodySpace K A × M.Point) × SignedInterval) →
      (BodySpace K A × SignedInterval) :=
    fun z => (z.1.1, z.2)
  have hq : Continuous q :=
    (continuous_fst.comp continuous_fst).prodMk continuous_snd
  have himage :
      q '' M.allChildrenZeroSet hA φ =
        M.projectedAllChildrenZeroSet hA φ := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨w.1.2, hw⟩
    · rintro ⟨x, hx⟩
      exact ⟨((z.1, x), z.2), hx, rfl⟩
  rw [← himage]
  exact (M.isCompact_allChildrenZeroSet hA φ).image hq
end NRR.PrimeConfigurationModel
