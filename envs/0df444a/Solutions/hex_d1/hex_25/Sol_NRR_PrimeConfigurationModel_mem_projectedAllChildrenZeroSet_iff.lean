-- Prove2me | solution 1 for NRR.PrimeConfigurationModel.mem_projectedAllChildrenZeroSet_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:18:51.43115+00:00
-- url     : https://prove2.me/submissions/26423575-317b-41f8-9873-95d24f02f70d

import Definitions.hex_a0.hex_52.Def_NRR_PrimeRefinement_SeparatorCertificate
import Definitions.hex_c5.hex_8b.Def_NRR_Multivalued_Separator_Complement
import Definitions.hex_3d.hex_07.Def_NRR_PrimeRefinement_ProjectedZeroSet
import Theorems.hex_c3.hex_9d.Thm_NRR_NiceMV_mem_allChildrenZeroSet_iff
import Theorems.hex_4d.hex_20.Thm_NRR_PrimeConfigurationModel_mem_allChildrenZeroSet_iff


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
    (φ : NiceMV (BodySpace K (A / (p : ℝ))))
    (z : BodySpace K A × SignedInterval) :
    z ∈ M.projectedAllChildrenZeroSet hA φ ↔
      ∃ x : M.Point,
        ∀ i : Fin p,
          φ.Zero (EMP.VariableBody.child M.sites hA hp.pos (z.1, x) i) z.2 := by
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨x, (M.mem_allChildrenZeroSet_iff hA φ ((z.1, x), z.2)).mp hx⟩
  · rintro ⟨x, hx⟩
    exact ⟨x, (M.mem_allChildrenZeroSet_iff hA φ ((z.1, x), z.2)).mpr hx⟩
end NRR.PrimeConfigurationModel
