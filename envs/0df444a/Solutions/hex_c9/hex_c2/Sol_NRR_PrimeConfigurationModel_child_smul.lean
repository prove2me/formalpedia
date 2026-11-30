-- Prove2me | solution 1 for NRR.PrimeConfigurationModel.child_smul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:28:57.904195+00:00
-- url     : https://prove2.me/submissions/4aaedcf6-0a0e-4cd4-aab1-f45d5bab27f1

import Definitions.hex_0e.hex_33.Def_NRR_PrimeModel_ModelSites
import Definitions.hex_a2.hex_02.Def_NRR_PrimeModel_ChildEquivariance
import Theorems.hex_30.hex_85.Thm_NRR_EMP_VariableBody_canonicalCellSet_relabel
import Theorems.hex_d1.hex_71.Thm_NRR_ConvexSubbody_ext
import Theorems.hex_ed.hex_36.Thm_NRR_EMP_NormalizedWeightSpace_ext
import Theorems.hex_e9.hex_14.Thm_NRR_EMP_VariableBody_WeightBox_ext
import Theorems.hex_01.hex_70.Thm_NRR_Geometry_ConvexBody_ext
import Theorems.hex_54.hex_83.Thm_NRR_NiceMV_ext
import Theorems.hex_d2.hex_02.Thm_NRR_PrimeConfigurationModel_toConfig_smul
import Theorems.hex_3d.hex_a1.Thm_SphereOddDegree_RP_hom_ext
attribute [local ext] NRR.ConvexSubbody.ext
attribute [local ext] NRR.EMP.NormalizedWeightSpace.ext
attribute [local ext] NRR.EMP.VariableBody.WeightBox.ext
attribute [local ext] NRR.Geometry.ConvexBody.ext
attribute [local ext] NRR.NiceMV.ext
attribute [local ext] SphereOddDegree.RP.hom_ext
attribute [local simp] NRR.PrimeConfigurationModel.toConfig_smul



set_option autoImplicit true
open NRR
open Geometry
variable {n p : ℕ}
variable {K : Geometry.ConvexBody Plane} {A : ℝ}
variable {hp : Nat.Prime p}
namespace NRR
namespace PrimeConfigurationModel
theorem _root_.solution
    (M : PrimeConfigurationModel hp)
    (hA : 0 < A) (C : BodySpace K A)
    (g : PrimeSymmetry hp) (x : M.Point) (i : Fin p) :
    EMP.VariableBody.child M.sites hA hp.pos (C, g • x) i =
      EMP.VariableBody.child M.sites hA hp.pos (C, x)
        ((PrimeSymmetry.toPerm hp g).symm i) := by
  apply Subtype.ext
  apply ConvexSubbody.ext
  change EMP.VariableBody.cellSet hA C (M.sites (g • x))
      (EMP.VariableBody.normalizedWeight hA hp.pos C (M.sites (g • x))) i = _
  change EMP.VariableBody.cellSet hA C (M.toConfig (g • x))
      (EMP.VariableBody.normalizedWeight hA hp.pos C (M.toConfig (g • x))) i = _
  rw [M.toConfig_smul, PrimeSymmetry.smul_config]
  change EMP.VariableBody.cellSet hA C
      (Config.relabel (PrimeSymmetry.toPerm hp g) (M.sites x))
      (EMP.VariableBody.normalizedWeight hA hp.pos C
        (Config.relabel (PrimeSymmetry.toPerm hp g) (M.sites x))) i = _
  exact EMP.VariableBody.canonicalCellSet_relabel hA hp.pos C (M.sites x)
    (PrimeSymmetry.toPerm hp g) i
end PrimeConfigurationModel
end NRR
