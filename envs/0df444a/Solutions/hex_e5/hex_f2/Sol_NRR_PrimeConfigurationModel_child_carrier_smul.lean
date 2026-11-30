-- Prove2me | solution 1 for NRR.PrimeConfigurationModel.child_carrier_smul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:40:34.864896+00:00
-- url     : https://prove2.me/submissions/12ee3733-b799-4dfc-906b-c239b90e91c0

import Definitions.hex_0e.hex_33.Def_NRR_PrimeModel_ModelSites
import Definitions.hex_a2.hex_02.Def_NRR_PrimeModel_ChildEquivariance
import Theorems.hex_c9.hex_c2.Thm_NRR_PrimeConfigurationModel_child_smul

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
    ((EMP.VariableBody.child M.sites hA hp.pos (C, g • x) i).body : Set Plane) =
      ((EMP.VariableBody.child M.sites hA hp.pos (C, x)
        ((PrimeSymmetry.toPerm hp g).symm i)).body : Set Plane) := by
  rw [M.child_smul hA C g x i]
end PrimeConfigurationModel
end NRR
