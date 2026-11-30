-- Prove2me | solution 1 for NRR.PrimeConfigurationModel.isClosed_projectedAllChildrenZeroSet
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:35:17.398122+00:00
-- url     : https://prove2.me/submissions/1b6eca8d-48bf-484f-9509-ede15a611fcd

import Definitions.hex_a0.hex_52.Def_NRR_PrimeRefinement_SeparatorCertificate
import Definitions.hex_c5.hex_8b.Def_NRR_Multivalued_Separator_Complement
import Definitions.hex_3d.hex_07.Def_NRR_PrimeRefinement_ProjectedZeroSet
import Theorems.hex_c6.hex_f9.Thm_NRR_PrimeConfigurationModel_isCompact_projectedAllChildrenZeroSet
import Theorems.hex_aa.hex_b6.Thm_NRR_Geometry_ConvexBody_isClosed
import Theorems.hex_06.hex_96.Thm_NRR_Halfspace_isClosed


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
    IsClosed (M.projectedAllChildrenZeroSet hA φ) :=
  (M.isCompact_projectedAllChildrenZeroSet hA φ).isClosed
end NRR.PrimeConfigurationModel
