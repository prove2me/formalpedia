-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NumbersDVR_PrincipalReductionOfBoundedGens_cls_eq_zero_98fecae06995
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T12:08:59.247546+00:00
-- url     : https://prove2.me/submissions/df56e166-52a9-4a5f-b65c-6e215413fca4

import Mathlib
import Definitions.hex_d1.hex_37.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsPowReductionCut
import Definitions.hex_fa.hex_52.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PPrincipalReductionOfBoundedGens
import Theorems.hex_a3.hex_64.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_PrincipalReductionOfBoundedGens_algebraMap_eq_zero_9272701f4401

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NumbersDVR
universe u
open Polynomial IsLocalRing
open GroundTheory.Heights₂.Heights.NumbersDVR.PrincipalReductionOfBoundedGens
variable {A : Type u} [CommRing A] [IsLocalRing A] (I : Ideal A)
variable {I}
namespace GroundTheory.Heights₂.Heights.NumbersDVR.PrincipalReductionOfBoundedGens
theorem _root_.solution {n : ℕ} {x : A} (hx : x ∈ maximalIdeal A * I ^ n) : cls I n x = 0 := by
  have : maximalIdeal A * I ^ n ≤ clsPreimage I n ⊥ := Ideal.mul_le.2 fun r hr t ht =>
    ⟨Ideal.mul_mem_left _ r ht, by rw [cls_smul r ht, algebraMap_eq_zero hr, zero_mul]; exact Submodule.zero_mem _⟩
  exact (Submodule.mem_bot _).1 (this hx).2
end GroundTheory.Heights₂.Heights.NumbersDVR.PrincipalReductionOfBoundedGens
