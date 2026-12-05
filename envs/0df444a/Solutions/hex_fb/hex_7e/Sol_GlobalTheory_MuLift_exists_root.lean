-- Prove2me | solution 1 for GlobalTheory.MuLift.exists_root
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:24:31.755511+00:00
-- url     : https://prove2.me/submissions/6e04b0a2-fb60-4008-87ab-59c54dec68dd

import Mathlib
import Definitions.hex_a7.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasWitness
import Definitions.hex_01.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugateCharacterOnLifts
import Definitions.hex_d2.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIdempotentSumAuxiliaryPlaces
import Definitions.hex_91.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TypePlacesNotPairwiseConjugate
import Definitions.hex_9c.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TameHeckeIntegralUnitsEqResidueCharProduct
import Definitions.hex_e9.hex_29.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PlaceOverTypePrimeDividesOrConjugate
import Definitions.hex_cf.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParahoricLevelLiftsExist
import Definitions.hex_d7.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IdempotentMulEqZeroOfOrthogonal
import Definitions.hex_b1.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TameOnBaseCharacter
import Theorems.hex_33.hex_7c.Thm_GlobalTheory_MuLift_orth_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.MuLift
theorem solution {R A : Type} [CommRing R] [CommRing A] (c : R →+* R) (hc : ∀ z, c (c z) = z) (S : Subring R)
    (hS : ∀ z ∈ S, c z ∈ S) (p : R →+* A) {e d : R} (he : e * e = e) (hef : e * c e = 0) (heS : e ∈ S)
    (hpe : p e = 0) (hpf : p (c e) = 0) (x : Rˣ) (hx : (x : R) = d * c x) (h1 : p x = 1) (h2 : (x : R) ∈ S)
    (h3 : ((x⁻¹ : Rˣ) : R) ∈ S) :
    ∃ y : Rˣ, (y : R) = d * c y ∧ p y = 1 ∧ (y : R) ∈ S ∧ ((y⁻¹ : Rˣ) : R) ∈ S ∧ c e * y = c e ∧ e * y = e * d := by
  have hf : c e * c e = c e := by rw [← map_mul, he]
  have hxx : ((x⁻¹ : Rˣ) : R) * x = 1 := x.inv_mul
  have hcx : c ((x⁻¹ : Rˣ) : R) * c x = 1 := by rw [← map_mul, hxx, map_one]
  have hw := orth_mul he hf hef hcx hxx
  let w : Rˣ := ⟨_, _, hw, (mul_comm _ _).trans hw⟩
  have hw1 : (w : R) = e * c ((x⁻¹ : Rˣ) : R) + c e * ((x⁻¹ : Rˣ) : R) + (1 - e - c e) := rfl
  have hw2 : ((w⁻¹ : Rˣ) : R) = e * c (x : R) + c e * (x : R) + (1 - e - c e) := rfl
  have hcw : c w = w := by
    rw [hw1]
    simp only [map_add, map_mul, map_sub, map_one, hc]
    ring
  have hm : ∀ a ∈ S, e * c a + c e * a + (1 - e - c e) ∈ S := fun a ha =>
    add_mem (add_mem (mul_mem heS (hS _ ha)) (mul_mem (hS _ heS) ha)) (sub_mem (sub_mem (one_mem _) heS) (hS _ heS))
  refine ⟨x * w, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Units.val_mul, map_mul, hcw, ← mul_assoc, ← hx]
  · rw [Units.val_mul, hw1]
    simp only [map_add, map_mul, map_sub, map_one, h1, hpe, hpf]
    ring
  · rw [Units.val_mul, hw1]
    exact mul_mem h2 (hm _ h3)
  · rw [mul_inv, Units.val_mul, hw2]
    exact mul_mem h3 (hm _ h2)
  · rw [Units.val_mul, hw1]
    linear_combination (x * c ((x⁻¹ : Rˣ) : R) - x) * hef + (x * ((x⁻¹ : Rˣ) : R) - x) * hf + c e * hxx
  · rw [Units.val_mul, hw1]
    linear_combination (x * c ((x⁻¹ : Rˣ) : R) - x) * he + (x * ((x⁻¹ : Rˣ) : R) - x) * hef +
      e * c ((x⁻¹ : Rˣ) : R) * hx + e * d * hcx
