-- Prove2me | solution 1 for GlobalTheory.CondTieChoice.normVal_eq_of_places
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T02:52:53.380524+00:00
-- url     : https://prove2.me/submissions/f7783e28-d6b3-4307-be39-e70ef12aae54

import Mathlib
import Definitions.hex_27.hex_e8.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_CommutingEndomorphismCondition
import Definitions.hex_21.hex_f1.Def_Formalism_LocalRingCardinality_DataNChTie
import Definitions.hex_3c.hex_80.Def_Formalism_SharpRestriction_LevelLetterCocycles_VKEqOfFrac
import Definitions.hex_9a.hex_a8.Def_Formalism_CharacterColumnKernels_IdempotentNormalForms_LengthKerOfDetEqZero
import Definitions.hex_c5.hex_51.Def_Formalism_SharpRestriction_LevelLetterCocycles_EndomorphismIndexBound
import Definitions.hex_d5.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemZpowersOfTameGen
import Definitions.hex_c7.hex_32.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConductorRootSubOneLengthLeTameValue
import Theorems.hex_1e.hex_9e.Thm_GlobalTheory_CondTieChoice_normVal_zero
import Theorems.hex_d9.hex_f1.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_88.hex_09.Thm_Formalism_MainNotions_Closed_imp
import Theorems.hex_7a.hex_a6.Thm_Formalism_MainNotions_ExistsIdealDenominator_ConjPl_symm
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_4d.hex_72.Thm_Formalism_ResultantValuation_AdjugateJacobi_key
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Module
open GlobalTheory GlobalTheory.CondTieChoice
open Formalism.MainNotions.BlochKatoReduction.Gen (nval)
namespace GlobalTheory.CondTieChoice
theorem _root_.solution {LL : Type} [Field LL] (vw : AddValuation LL (WithTop ℤ))
    {R1 R2 : Type} [CommRing R1] [IsDomain R1] [IsDiscreteValuationRing R1]
    [CommRing R2] [IsDomain R2] [IsDiscreteValuationRing R2]
    (e1 : LL →+* FractionRing R1) (e2 : LL →+* FractionRing R2)
    (h1 : ∀ y, 0 ≤ vw y ↔ e1 y ∈ (algebraMap R1 (FractionRing R1)).range)
    (h2 : ∀ y, 0 ≤ vw y ↔ e2 y ∈ (algebraMap R2 (FractionRing R2)).range)
    (l : ℕ) (hl1 : ((l : ℕ) : R1) ∈ IsLocalRing.maximalIdeal R1) (hl2 : ((l : ℕ) : R2) ∈ IsLocalRing.maximalIdeal R2)
    (hl10 : ((l : ℕ) : R1) ≠ 0) (hl20 : ((l : ℕ) : R2) ≠ 0)
    (x : LL) (a : R1) (b : R2) (ha : e1 x = algebraMap R1 _ a) (hb : e2 x = algebraMap R2 _ b) :
    nval R1 l a = nval R2 l b := by

  have mem : ∀ {R : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] (e : LL →+* FractionRing R)
      (c : R), ((l : ℕ) : R) ≠ 0 → e x = algebraMap R _ c → ∀ p q : ℕ,
      (e (x ^ p * ((l : LL) ^ q)⁻¹) ∈ (algebraMap R (FractionRing R)).range ↔ ((l : ℕ) : R) ^ q ∣ c ^ p) := by
    intro R _ _ _ e c hl0 hc p q
    have hlK : (algebraMap R (FractionRing R)) (((l : ℕ) : R) ^ q) ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective R (FractionRing R))).2 (pow_ne_zero q hl0)
    have he : e (x ^ p * ((l : LL) ^ q)⁻¹) =
        algebraMap R (FractionRing R) (c ^ p) * (algebraMap R (FractionRing R) (((l : ℕ) : R) ^ q))⁻¹ := by
      rw [map_mul, map_pow, map_inv₀, map_pow, map_natCast, hc, map_pow, map_pow, map_natCast]
    rw [he, RingHom.mem_range]
    constructor
    · rintro ⟨d, hd⟩
      refine ⟨d, IsFractionRing.injective R (FractionRing R) ?_⟩
      rw [map_mul, hd, mul_comm, mul_assoc, inv_mul_cancel₀ hlK, mul_one]
    · rintro ⟨d, hd⟩
      refine ⟨d, ?_⟩
      rw [hd, map_mul, mul_comm, ← mul_assoc, inv_mul_cancel₀ hlK, one_mul]
  have key : ∀ p q : ℕ, ((l : ℕ) : R1) ^ q ∣ a ^ p ↔ ((l : ℕ) : R2) ^ q ∣ b ^ p := by
    intro p q
    rw [← mem e1 a hl10 ha p q, ← mem e2 b hl20 hb p q, ← h1, ← h2]
  by_cases ha0 : a = 0
  · have hx : x = 0 := by
      have : e1 x = 0 := by rw [ha, ha0, map_zero]
      exact (map_eq_zero_iff e1 e1.injective).1 this
    have hb0 : b = 0 := by
      have : algebraMap R2 (FractionRing R2) b = 0 := by rw [← hb, hx, map_zero]
      exact (map_eq_zero_iff _ (IsFractionRing.injective R2 (FractionRing R2))).1 this
    rw [ha0, hb0, normVal_zero, normVal_zero]
  have hb0 : b ≠ 0 := by
    intro hb0
    apply ha0
    have hx : x = 0 := by
      have : e2 x = 0 := by rw [hb, hb0, map_zero]
      exact (map_eq_zero_iff e2 e2.injective).1 this
    have : algebraMap R1 (FractionRing R1) a = 0 := by rw [← ha, hx, map_zero]
    exact (map_eq_zero_iff _ (IsFractionRing.injective R1 (FractionRing R1))).1 this

  obtain ⟨A1, hA1⟩ : ∃ n : ℕ, IsDiscreteValuationRing.addVal R1 ((l : ℕ) : R1) = n :=
    ENat.ne_top_iff_exists.mp (by rw [Ne, IsDiscreteValuationRing.addVal_eq_top_iff]; exact hl10) |>.imp fun _ h => h.symm
  obtain ⟨A2, hA2⟩ : ∃ n : ℕ, IsDiscreteValuationRing.addVal R2 ((l : ℕ) : R2) = n :=
    ENat.ne_top_iff_exists.mp (by rw [Ne, IsDiscreteValuationRing.addVal_eq_top_iff]; exact hl20) |>.imp fun _ h => h.symm
  obtain ⟨B1, hB1⟩ : ∃ n : ℕ, IsDiscreteValuationRing.addVal R1 a = n :=
    ENat.ne_top_iff_exists.mp (by rw [Ne, IsDiscreteValuationRing.addVal_eq_top_iff]; exact ha0) |>.imp fun _ h => h.symm
  obtain ⟨B2, hB2⟩ : ∃ n : ℕ, IsDiscreteValuationRing.addVal R2 b = n :=
    ENat.ne_top_iff_exists.mp (by rw [Ne, IsDiscreteValuationRing.addVal_eq_top_iff]; exact hb0) |>.imp fun _ h => h.symm
  have hdiv : ∀ {R : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] (c : R) (A B : ℕ),
      IsDiscreteValuationRing.addVal R ((l : ℕ) : R) = A → IsDiscreteValuationRing.addVal R c = B →
      ∀ p q : ℕ, (((l : ℕ) : R) ^ q ∣ c ^ p ↔ q * A ≤ p * B) := by
    intro R _ _ _ c A B hA hB p q
    rw [← IsDiscreteValuationRing.addVal_le_iff_dvd, IsDiscreteValuationRing.addVal_pow,
      IsDiscreteValuationRing.addVal_pow, hA, hB, nsmul_eq_mul, nsmul_eq_mul]
    exact_mod_cast Iff.rfl
  have k2 : ∀ p q : ℕ, q * A1 ≤ p * B1 ↔ q * A2 ≤ p * B2 := by
    intro p q
    rw [← hdiv a A1 B1 hA1 hB1, ← hdiv b A2 B2 hA2 hB2]
    exact key p q
  have e1' := (k2 A1 B1).1 (by rw [mul_comm])
  have e2' := (k2 A2 B2).2 (by rw [mul_comm])
  have hA10 : A1 ≠ 0 := by
    intro h0
    rw [h0, Nat.cast_zero, IsDiscreteValuationRing.addVal_eq_zero_iff] at hA1
    exact (IsLocalRing.mem_maximalIdeal _).1 hl1 hA1
  have hA20 : A2 ≠ 0 := by
    intro h0
    rw [h0, Nat.cast_zero, IsDiscreteValuationRing.addVal_eq_zero_iff] at hA2
    exact (IsLocalRing.mem_maximalIdeal _).1 hl2 hA2
  have heq : B1 * A2 = B2 * A1 := by
    apply le_antisymm
    · linarith
    · linarith
  unfold nval
  rw [hA1, hB1, hA2, hB2, ENat.toNat_coe, ENat.toNat_coe, ENat.toNat_coe, ENat.toNat_coe,
    div_eq_div_iff (by exact_mod_cast hA10) (by exact_mod_cast hA20)]
  exact_mod_cast heq
end GlobalTheory.CondTieChoice
