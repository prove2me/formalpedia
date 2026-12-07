-- Prove2me | solution 2 for GlobalTheory.BaseRing.isDedekindDomain_RZ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-07T20:52:27.370867+00:00
-- url     : https://prove2.me/submissions/5174fa84-2e94-41f4-b800-722aed12afb0

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6a.hex_f4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Splits
import Definitions.hex_42.hex_3e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GtBaseChangeSt
import Definitions.hex_92.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_AuxiliaryInertOddPrime
import Definitions.hex_e4.hex_51.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IntOfPrimeMulSq
import Definitions.hex_79.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CmModelCoefficientSubringDedekindCompatibleEmbed
import Theorems.hex_01.hex_d3.Thm_GlobalTheory_BaseRing_finiteDimensional_KA
import Theorems.hex_0e.hex_25.Thm_GlobalTheory_BaseRing_RZ_le_KA
import Theorems.hex_39.hex_48.Thm_GlobalTheory_BaseRing_mem_RZ_of_isIntegral
import Theorems.hex_ca.hex_84.Thm_GlobalTheory_BaseRing_exists_pow_mul_isIntegral
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.BaseRing
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct Pointwise
open GlobalTheory.Models
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
namespace GlobalTheory.BaseRing
theorem _root_.solution (l : Level H) {S e : ℕ} (hS : 0 < S) (hA : l.A ∣ S ^ e) :
    IsDedekindDomain (RZ H S l.A) := by
  have := finiteDimensional_KA l
  have : NumberField (KA l) := {}
  have hint : ∀ y : KA l, IsIntegral ℤ (y : ℂ) ↔ IsIntegral ℤ y := fun y =>
    isIntegral_algHom_iff ((KA l).val.restrictScalars ℤ) Subtype.val_injective
  let φ : 𝓞 (KA l) →+* RZ H S l.A :=
    ((KA l).val.toRingHom.comp (algebraMap (𝓞 (KA l)) (KA l))).codRestrict _ fun a =>
      mem_RZ_of_isIntegral l hS hA (a : KA l).2 ((hint _).mpr a.isIntegral_coe)
  have hφ : ∀ a, (φ a : ℂ) = ((a : KA l) : ℂ) := fun _ => rfl
  letI : Algebra (𝓞 (KA l)) (RZ H S l.A) := φ.toAlgebra
  have hS' : (S : ℂ) ≠ 0 := by exact_mod_cast hS.ne'
  have hi : (S : ℂ)⁻¹ ∈ RZ H S l.A := Subring.subset_closure (by simp)
  have : IsLocalization (Submonoid.powers (S : 𝓞 (KA l))) (RZ H S l.A) := by
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨_, k, rfl⟩
      simp only [map_pow, map_natCast]
      refine IsUnit.pow k (IsUnit.of_mul_eq_one ⟨_, hi⟩ (Subtype.ext ?_))
      simp [hS']
    · intro z
      obtain ⟨k, hk⟩ := exists_pow_mul_isIntegral H hS l.A_pos z.2
      have hm : (S : ℂ) ^ k * z ∈ KA l :=
        mul_mem (pow_mem (natCast_mem _ S) k) (RZ_le_KA l S z.2)
      refine ⟨(⟨⟨_, hm⟩, (hint _).mp hk⟩, ⟨_, k, rfl⟩), Subtype.ext ?_⟩
      simp only [map_pow, map_natCast]
      push_cast
      exact mul_comm _ _
    · intro x y h
      refine ⟨1, ?_⟩
      have : x = y := RingOfIntegers.ext (Subtype.ext (by
        rw [← hφ, ← hφ]; exact congrArg Subtype.val h))
      rw [this]
  exact IsLocalization.isDedekindDomain (𝓞 (KA l))
    (powers_le_nonZeroDivisors_of_noZeroDivisors (Nat.cast_ne_zero.mpr hS.ne' : (S : 𝓞 (KA l)) ≠ 0)) _
end GlobalTheory.BaseRing
