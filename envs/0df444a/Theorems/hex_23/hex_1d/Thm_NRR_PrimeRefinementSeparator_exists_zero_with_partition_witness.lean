-- Prove2me | Theorems.hex_23.hex_1d.Thm_NRR_PrimeRefinementSeparator_exists_zero_with_partition_witness
-- name    : NRR.PrimeRefinementSeparator.exists_zero_with_partition_witness
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:19:15.244083+00:00
-- url     : https://prove2.me/theorems/231d8ff0-8169-5596-b171-33967c75253d
-- title:
--   Prime Refinement Separator: exists zero with partition witness
-- statement:
--   Every parent body has at least one parameter value on the refined zero set, and that value
--   comes with a simultaneous child-zero configuration.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimeRefinement/SeparatorCertificate.lean#L97-L108
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimeRefinement/SeparatorCertificate.lean#L97-L108

import Definitions.hex_a1.hex_1c.Def_NRR_PrimeModel_ChildTestMap
import Definitions.hex_6e.hex_08.Def_NRR_Multivalued_Separator_ToNiceMV
import Definitions.hex_43.hex_a3.Def_NRR_Multivalued_Separator_Fibers
import Definitions.hex_d6.hex_97.Def_NRR_EMP_VariableBody_Partition
import Definitions.hex_a0.hex_52.Def_NRR_PrimeRefinement_SeparatorCertificate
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

theorem NRR.PrimeRefinementSeparator.exists_zero_with_partition_witness
    [Nonempty (BodySpace K A)]
    (C : BodySpace K A) :
    ∃ y : SignedInterval,
      S.toNiceMV.Zero C y ∧
        ∃ x : M.Point,
          ∃ W : EMP.VariableBody.Witness M.sites hA hp.pos (C, x),
            ∀ i : Fin p, φ.Zero (W.child i) y := by sorry
