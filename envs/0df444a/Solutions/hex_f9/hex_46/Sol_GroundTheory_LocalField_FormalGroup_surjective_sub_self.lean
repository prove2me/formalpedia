-- Prove2me | solution 1 for GroundTheory.LocalField.FormalGroup.surjective_sub_self
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:37:21.894184+00:00
-- url     : https://prove2.me/submissions/6e3794d2-9ae1-4368-864a-5d696957412b

import Mathlib
import Definitions.hex_35.hex_0e.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsLimitOfApprox
import Definitions.hex_bf.hex_ba.Def_GroundTheory_LocalFields_FormalGroups_FrobeniusTwist
import Theorems.hex_6b.hex_ff.Thm_GroundTheory_LocalField_FormalGroup_irreducible_algebraMap
import Theorems.hex_2a.hex_4a.Thm_GroundTheory_LocalField_FormalGroup_exists_sub_mul_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.LocalField GroundTheory.LocalField.FormalGroup
open IsLocalRing
variable {A B : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CommRing B] [IsDomain B] [IsDiscreteValuationRing B] [Algebra A B]
  [Finite (ResidueField A)] [IsAlgClosed (ResidueField B)] [IsAdicComplete (maximalIdeal B) B]
  (hunr : (maximalIdeal A).map (algebraMap A B) = maximalIdeal B)
  (σ : B →ₐ[A] B)
  (hσ : ∀ x : B, residue B (σ x) = residue B x ^ Nat.card (ResidueField A))
include hunr hσ
namespace GroundTheory.LocalField.FormalGroup
theorem _root_.solution : Function.Surjective fun x : B => σ x - x := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible A
  intro c
  obtain ⟨x, hx⟩ := exists_sub_mul_eq σ hσ (irreducible_algebraMap hunr hπ) 1 c
  exact ⟨x, by simpa using hx⟩
end GroundTheory.LocalField.FormalGroup
