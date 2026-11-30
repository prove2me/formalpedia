-- Prove2me | solution 1 for GlobalTheory.regular_of_forall_padic_point_norm_le_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T18:22:02.553801+00:00
-- url     : https://prove2.me/submissions/7687db53-c47e-4f30-acf9-18e1b01c3be2

import Mathlib
import Definitions.hex_96.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsDiscreteValuationRingIntegralClosurePadicInt
import Definitions.hex_33.hex_af.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_IsOpenOfMemIrreducibleComponentsOfFinite
import Definitions.hex_0b.hex_35.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_ExistsUniquePointOfRingHom
import Definitions.hex_75.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueExtensionOfForallNormLeOne
import Theorems.hex_5f.hex_a9.Thm_GlobalTheory_exists_notMem_mul_eq_of_forall_norm_le_one
import Theorems.hex_8d.hex_b5.Thm_GlobalTheory_mem_range_stalk_of_forall_norm_le_one
import Theorems.hex_46.hex_2c.Thm_GlobalTheory_exists_germToFunctionField_eq_of_forall_norm_le_one
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open IsLocalRing
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
local notation "genericPt(" p ", " K ", " y ")" =>
  Spec.map (CommRingCat.ofHom (algebraMap (integralClosure ℤ_[p] K) K)) ≫ y
variable {Z : Scheme.{0}} [IsIntegral Z] (π : Z ⟶ Spec (.of ℤ)) [Flat π] [LocallyOfFiniteType π]
include π
omit π [IsIntegral Z] [Flat π] [LocallyOfFiniteType π]
namespace GlobalTheory
theorem _root_.solution :
    (∀ (p : ℕ) [Fact p.Prime] (A : Type*) [CommRing A] [IsDomain A] [CharZero A]
      [Algebra.FiniteType ℤ A] (m : Ideal A) [m.IsMaximal], (p : A) ∈ m →
      IsIntegrallyClosed (Localization.AtPrime m) → ∀ a : A, a ≠ 0 → ∀ φ : Localization.Away a,
      (∀ (K : IntermediateField ℚ_[p] (PadicAlgCl p)) [FiniteDimensional ℚ_[p] K]
        (y : A →+* integralClosure ℤ_[p] K) (hya : y a ≠ 0),
        (maximalIdeal (integralClosure ℤ_[p] K)).comap y = m →
          ‖(IsLocalization.Away.lift a (isUnit_val_comp_of_ne_zero y hya) φ :
            PadicAlgCl p)‖ ≤ 1) →
      ∃ s ∉ m, ∃ b : A, algebraMap A _ s * φ = algebraMap A _ b) ∧
    ∀ (Z : Scheme.{0}) [IsIntegral Z] (π : Z ⟶ Spec (.of ℤ)) [Flat π] [LocallyOfFiniteType π]
      (U : Z.Opens) [Nonempty U] (φ : Γ(Z, U)),
      (∀ (p : ℕ) [Fact p.Prime] (x : Z), IsClosed ({x} : Set Z) → (p : Z.residueField x) = 0 →
        IsIntegrallyClosed (Z.presheaf.stalk x) →
        (∀ (K : IntermediateField ℚ_[p] (PadicAlgCl p)) [FiniteDimensional ℚ_[p] K]
          (y : Spec (.of (integralClosure ℤ_[p] K)) ⟶ Z) (hy : ⊤ ≤ (genericPt(p, K, y)) ⁻¹ᵁ U),
          y (closedPoint (integralClosure ℤ_[p] K)) = x →
            ‖(((Scheme.ΓSpecIso (.of K)).hom ((genericPt(p, K, y)).appLE U ⊤ hy φ) : K) :
              PadicAlgCl p)‖ ≤ 1) →
        Z.germToFunctionField U φ ∈ (algebraMap (Z.presheaf.stalk x) Z.functionField).range) ∧
      (IsNormalScheme Z → ∀ (W : Z.Opens) [Nonempty W],
        (∀ (p : ℕ) [Fact p.Prime] (K : IntermediateField ℚ_[p] (PadicAlgCl p))
          [FiniteDimensional ℚ_[p] K] (y : Spec (.of (integralClosure ℤ_[p] K)) ⟶ Z)
          (hy : ⊤ ≤ (genericPt(p, K, y)) ⁻¹ᵁ U), y (closedPoint (integralClosure ℤ_[p] K)) ∈ W →
            ‖(((Scheme.ΓSpecIso (.of K)).hom ((genericPt(p, K, y)).appLE U ⊤ hy φ) : K) :
              PadicAlgCl p)‖ ≤ 1) →
        ∃ ψ : Γ(Z, W), Z.germToFunctionField W ψ = Z.germToFunctionField U φ) :=
  ⟨fun _ _ _ _ _ _ _ m _ hp _ _ ha _ h =>
      exists_notMem_mul_eq_of_forall_norm_le_one m hp (Localization.AtPrime m) ha h,
    fun _ _ π _ _ _ _ _ => ⟨fun _ _ _ hx hp _ h => mem_range_stalk_of_forall_norm_le_one π hx hp h,
      fun _ W _ h => exists_germToFunctionField_eq_of_forall_norm_le_one π W h⟩⟩
end GlobalTheory
