-- Prove2me | Theorems.hex_23.hex_92.Thm_NRR_PrimeRefinementSeparator_zero_lifts_to_all_children
-- name    : NRR.PrimeRefinementSeparator.zero_lifts_to_all_children
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:15:32.630315+00:00
-- url     : https://prove2.me/theorems/2392ca9d-7652-5bbf-b810-d80228ec23a8
-- title:
--   Prime Refinement Separator: zero lifts to all children
-- statement:
--   Every zero of the output nice multivalued function lifts to a configuration at which all
--   canonical equal-area children are zeros of the input function.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimeRefinement/SeparatorCertificate.lean#L67-L78
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimeRefinement/SeparatorCertificate.lean#L67-L78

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

theorem NRR.PrimeRefinementSeparator.zero_lifts_to_all_children
    [Nonempty (BodySpace K A)]
    {C : BodySpace K A} {y : SignedInterval}
    (hy : S.toNiceMV.Zero C y) :
    ∃ x : M.Point,
      ∀ i : Fin p,
        φ.Zero (EMP.VariableBody.child M.sites hA hp.pos (C, x) i) y := by sorry
