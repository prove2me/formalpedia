-- Prove2me | solution 1 for NRR.PrimeRefinementSeparator.zero_lifts_to_partition_witness
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:20:50.08362+00:00
-- url     : https://prove2.me/submissions/7a90f6af-76b0-42b1-aa72-ddaa5cf02b45

import Definitions.hex_a1.hex_1c.Def_NRR_PrimeModel_ChildTestMap
import Definitions.hex_6e.hex_08.Def_NRR_Multivalued_Separator_ToNiceMV
import Definitions.hex_43.hex_a3.Def_NRR_Multivalued_Separator_Fibers
import Definitions.hex_d6.hex_97.Def_NRR_EMP_VariableBody_Partition
import Definitions.hex_a0.hex_52.Def_NRR_PrimeRefinement_SeparatorCertificate
import Theorems.hex_23.hex_92.Thm_NRR_PrimeRefinementSeparator_zero_lifts_to_all_children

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
    {C : BodySpace K A} {y : SignedInterval}
    (hy : S.toNiceMV.Zero C y) :
    ∃ x : M.Point,
      ∃ W : EMP.VariableBody.Witness M.sites hA hp.pos (C, x),
        ∀ i : Fin p, φ.Zero (W.child i) y := by
  obtain ⟨x, hx⟩ := S.zero_lifts_to_all_children hy
  let W := EMP.VariableBody.witness M.sites hA hp.pos (C, x)
  refine ⟨x, W, ?_⟩
  intro i
  exact hx i
end NRR.PrimeRefinementSeparator
