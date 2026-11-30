-- Prove2me | solution 1 for GroundTheory.LocalField.FormalGroup.exists_residue_sub_mul_add_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T07:43:52.450825+00:00
-- url     : https://prove2.me/submissions/5bad96e6-3862-4ab6-a914-5cf58bb4ba2d

import Mathlib
import Definitions.hex_35.hex_0e.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsLimitOfApprox
import Definitions.hex_bf.hex_ba.Def_GroundTheory_LocalFields_FormalGroups_FrobeniusTwist
import Theorems.hex_f2.hex_a7.Thm_GroundTheory_LocalField_FormalGroup_one_lt_card_residueField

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
  [Finite (ResidueField A)] [IsAlgClosed (ResidueField B)]
  (σ : B →ₐ[A] B)
  (hσ : ∀ x : B, residue B (σ x) = residue B x ^ Nat.card (ResidueField A))
include hσ
namespace GroundTheory.LocalField.FormalGroup
theorem _root_.solution (v w : B) :
    ∃ z : B, residue B (σ z - v * z + w) = 0 := by
  open Polynomial in
  set q := Nat.card (ResidueField A)
  have hq : 1 < q := one_lt_card_residueField
  set a := residue B v
  set b := residue B w
  have hlow : (C b - C a * X : (ResidueField B)[X]).degree < (X ^ q : (ResidueField B)[X]).degree := by
    rw [degree_X_pow]
    refine lt_of_le_of_lt (degree_sub_le _ _) (max_lt ?_ ?_)
    · exact lt_of_le_of_lt degree_C_le (by exact_mod_cast (by omega : 0 < q))
    · exact lt_of_le_of_lt (degree_C_mul_X_le a) (by exact_mod_cast hq)
  have hdeg : (X ^ q + (C b - C a * X) : (ResidueField B)[X]).degree = q := by
    rw [degree_add_eq_left_of_degree_lt hlow, degree_X_pow]
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (X ^ q + (C b - C a * X) : (ResidueField B)[X])
    (by rw [hdeg]; exact_mod_cast (by omega : q ≠ 0))
  obtain ⟨z', rfl⟩ := residue_surjective z
  refine ⟨z', ?_⟩
  simp only [IsRoot, eval_add, eval_sub, eval_pow, eval_X, eval_C, eval_mul] at hz
  rw [map_add, map_sub, map_mul, hσ]
  linear_combination hz
end GroundTheory.LocalField.FormalGroup
