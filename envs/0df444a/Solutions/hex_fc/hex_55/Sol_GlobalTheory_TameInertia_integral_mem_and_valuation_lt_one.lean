-- Prove2me | solution 1 for GlobalTheory.TameInertia.integral_mem_and_valuation_lt_one
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:58:11.707769+00:00
-- url     : https://prove2.me/submissions/e553e149-f4ad-4a08-b5af-1eae7b1c9c95

import Definitions.hex_dd.hex_9c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TateUnramifiedOfTorsionUnramified_0b5d84df6035189c
import Definitions.hex_af.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_OfDerivationFnOn
import Definitions.hex_40.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubMemPowSucc
import Definitions.hex_67.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InertiaPowFixesOfCommutative
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj Pointwise
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.HTLat GlobalTheory.Published GlobalTheory.Published.AbVarRed IsLocalRing
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TameInertia
theorem solution : ∀ (R K Ω : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K] [Field Ω] [Algebra K Ω] [Algebra R Ω] [IsScalarTower R K Ω] (V : ValuationSubring Ω), IsAbove R K V.toSubring → (∀ x : Ω, IsIntegral R x → x ∈ V) ∧ ∀ r : R, (V.valuation (algebraMap R Ω r) < 1 ↔ r ∈ maximalIdeal R) := by
  intro R K Ω _ _ _ _ _ _ _ _ _ _ V hV
  have memV : ∀ a : K, algebraMap K Ω a ∈ V ↔ a ∈ (algebraMap R K).range := fun a => by
    rw [← hV]; rfl
  have hRV : ∀ r : R, algebraMap R Ω r ∈ V := fun r => by
    rw [IsScalarTower.algebraMap_apply R K Ω]
    exact (memV _).2 ⟨r, rfl⟩
  refine ⟨fun x hx => ?_, fun r => ?_⟩
  · letI : Algebra R V := ((algebraMap R Ω).codRestrict V hRV).toAlgebra
    haveI : IsScalarTower R V Ω := .of_algebraMap_eq fun _ => rfl
    have hxV : IsIntegral V x := hx.tower_top
    obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 hxV
    exact y.2
  · constructor
    · intro h
      by_contra hr
      have hu : IsUnit r := by simpa [mem_maximalIdeal, mem_nonunits_iff] using hr
      obtain ⟨u, rfl⟩ := hu
      have h1 : V.valuation (algebraMap R Ω (u : R)) * V.valuation (algebraMap R Ω ((u⁻¹ : Rˣ) : R)) = 1 := by
        rw [← map_mul, ← map_mul, Units.mul_inv, map_one, map_one]
      have h2 : V.valuation (algebraMap R Ω ((u⁻¹ : Rˣ) : R)) ≤ 1 := (V.valuation_le_one_iff _).2 (hRV _)
      have h3 : V.valuation (algebraMap R Ω (u : R)) * V.valuation (algebraMap R Ω ((u⁻¹ : Rˣ) : R)) < 1 :=
        mul_lt_one_of_lt_of_le h h2
      rw [h1] at h3
      exact lt_irrefl _ h3
    · intro hr
      by_contra h
      have hle : V.valuation (algebraMap R Ω r) = 1 :=
        le_antisymm ((V.valuation_le_one_iff _).2 (hRV r)) (not_lt.1 h)
      have hne : algebraMap R Ω r ≠ 0 := fun e => by rw [e, map_zero] at hle; exact zero_ne_one hle
      have hinv : (algebraMap R Ω r)⁻¹ ∈ V := by
        rw [← V.valuation_le_one_iff, map_inv₀, hle, inv_one]
      rw [IsScalarTower.algebraMap_apply R K Ω, ← map_inv₀] at hinv
      obtain ⟨s, hs⟩ := (memV _).1 hinv
      have hrK : algebraMap R K r ≠ 0 := by
        rw [IsScalarTower.algebraMap_apply R K Ω] at hne
        exact fun e => hne (by rw [e, map_zero])
      have hrs : algebraMap R K (r * s) = algebraMap R K 1 := by
        rw [map_mul, hs, mul_inv_cancel₀ hrK, map_one]
      have := IsFractionRing.injective R K hrs
      exact (mem_maximalIdeal _ |>.1 hr) ⟨⟨r, s, this, by rw [mul_comm]; exact this⟩, rfl⟩
