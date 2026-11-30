-- Prove2me | solution 1 for NRR.PrimeRefinementSeparator.zero_toNiceMV_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:18:49.720841+00:00
-- url     : https://prove2.me/submissions/c625b632-4090-4abe-b897-89e4e7762c38

import Definitions.hex_a1.hex_1c.Def_NRR_PrimeModel_ChildTestMap
import Definitions.hex_6e.hex_08.Def_NRR_Multivalued_Separator_ToNiceMV
import Definitions.hex_43.hex_a3.Def_NRR_Multivalued_Separator_Fibers
import Definitions.hex_d6.hex_97.Def_NRR_EMP_VariableBody_Partition
import Definitions.hex_a0.hex_52.Def_NRR_PrimeRefinement_SeparatorCertificate
import Theorems.hex_9d.hex_57.Thm_NRR_TopBottomSeparator_zero_toNiceMV_iff


set_option autoImplicit true
open NRR
open Geometry
variable {p : ℕ} {hp : Nat.Prime p}
variable {K : Geometry.ConvexBody Plane} {A : ℝ}
open NRR.PrimeRefinementSeparator
variable {M : PrimeConfigurationModel hp} {hA : 0 < A}
variable {φ : NiceMV (BodySpace K (A / (p : ℝ)))}
variable (S : PrimeRefinementSeparator (hp := hp) (K := K) (A := A)
  (M := M) (hA := hA) φ)
namespace NRR.PrimeRefinementSeparator
theorem _root_.solution
    [Nonempty (BodySpace K A)]
    (C : BodySpace K A) (y : SignedInterval) :
    S.toNiceMV.Zero C y ↔ (C, y) ∈ S.separator.carrier :=
  S.separator.zero_toNiceMV_iff C y
end NRR.PrimeRefinementSeparator
