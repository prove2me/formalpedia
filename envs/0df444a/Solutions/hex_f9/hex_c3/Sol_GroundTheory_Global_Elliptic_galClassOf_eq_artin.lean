-- Prove2me | solution 1 for GroundTheory.Global.Elliptic.galClassOf_eq_artin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:06:50.448199+00:00
-- url     : https://prove2.me/submissions/2c013413-e606-433b-ba37-8607868233d7

import Mathlib
import Definitions.hex_50.hex_1a.Def_GroundTheory_GlobalFields_ComplexMultiplication_HilbertClassFieldModels
import Definitions.hex_6e.hex_e6.Def_GroundTheory_GlobalFields_ClassFieldConsequences_HilbertClassField
import Definitions.hex_78.hex_e9.Def_GroundTheory_GlobalFields_TateThesis_Chebotarev
import Definitions.hex_fb.hex_69.Def_GroundTheory_GlobalFields_Artin_InflationTower
import Definitions.hex_8b.hex_23.Def_GroundTheory_GlobalFields_Artin_OneDim
import Definitions.hex_ac.hex_c1.Def_GroundTheory_GlobalFields_CompletionAtPlace_Inertia
import Definitions.hex_15.hex_31.Def_GroundTheory_GlobalFields_ComplexMultiplication_HilbertClassFieldArtin
import Theorems.hex_28.hex_aa.Thm_GroundTheory_Global_Elliptic_galRestrict_eq_of_isArithFrobAt
import Theorems.hex_79.hex_bd.Thm_GroundTheory_Global_Elliptic_ELL_map_mul
import Theorems.hex_45.hex_bb.Thm_GroundTheory_Global_Elliptic_frobenius_at_primes_of_degree_one
import Theorems.hex_37.hex_50.Thm_GroundTheory_Global_InfinitePlace_nonempty_placesOver
import Theorems.hex_ee.hex_6b.Thm_GroundTheory_Global_hasDirichletDensity_inter_degreeOnePrimes_iff
import Theorems.hex_4f.hex_46.Thm_GroundTheory_Global_hasDirichletDensity_setOf_arithFrobAt_mem
import Theorems.hex_a0.hex_44.Thm_GroundTheory_Global_hasDirichletDensity_zero_of_finite
import Theorems.hex_4b.hex_6c.Thm_GroundTheory_Global_nonempty_placesOver
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open GroundTheory.Global.Elliptic
noncomputable section
open NumberField IsDedekindDomain Module IntermediateField WeierstrassCurve GroundTheory.Arith.Abelian
open scoped nonZeroDivisors
variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ] (hK : finrank ℚ K = 2)
  [IsTotallyComplex K]
include hK
namespace GroundTheory.Global.Elliptic
theorem _root_.solution (L : IntermediateField K ℂ) [FiniteDimensional K L] [IsGalois K L]
    (hHL : hilbertClassField K ℂ ≤ L) (hL : ∀ x : ELL K, ELL.j x ∈ L)
    (E : ELL K → WeierstrassCurve L) [∀ x, (E x).IsElliptic]
    (hE : ∀ x, ∃ h : Nonempty (isogEnd ((E x).baseChange ℂ) ≃+* 𝓞 K),
      (⟨(E x).baseChange ℂ, h⟩ : CMCurve K).toEll = x)
    (hiso : ∀ x y, Nonempty (Isogeny (E x) (E y))) (τ : L ≃ₐ[K] L) :
    galClassOf hK L hL τ = (hilbertClassFieldArtinEquiv K ℂ).symm (galRestrict hHL τ) := by
  classical
  haveI : NumberField L := NumberField.of_module_finite K L
  set β : (L ≃ₐ[K] L) →* ClassGroup (𝓞 K) :=
    (hilbertClassFieldArtinEquiv K ℂ).symm.toMonoidHom.comp (galRestrict hHL)
  change galClassOf hK L hL τ = β τ
  obtain ⟨S, hS, hfrob⟩ := frobenius_at_primes_of_degree_one hK hL E hE hiso
  have key : ∀ v : HeightOneSpectrum (𝓞 K), v ∉ S → v ∈ degreeOnePrimes ℚ K →
      ∀ w : HeightOneSpectrum (𝓞 L), w.asIdeal.LiesOver v.asIdeal →
        galClassOf hK L hL (arithFrobAt (𝓞 K) (L ≃ₐ[K] L) w.asIdeal) =
          β (arithFrobAt (𝓞 K) (L ≃ₐ[K] L) w.asIdeal) := by
    intro v hvS hv1 w hw
    have hσ := IsArithFrobAt.arithFrobAt (𝓞 K) (L ≃ₐ[K] L) w.asIdeal
    rw [((hfrob v hvS hv1 w).2.1 _ hσ).1]
    change _ = (hilbertClassFieldArtinEquiv K ℂ).symm (galRestrict hHL _)
    rw [galRestrict_eq_of_isArithFrobAt hHL v w _ hσ, MulEquiv.symm_apply_apply]
  set C : Set (L ≃ₐ[K] L) := {ρ | IsConj τ ρ}
  have hC : ∀ σ ∈ C, ∀ ρ : L ≃ₐ[K] L, ρ * σ * ρ⁻¹ ∈ C := fun σ hσ ρ ↦
    IsConj.trans hσ (isConj_iff.2 ⟨ρ, rfl⟩)
  have hdens := hasDirichletDensity_setOf_arithFrobAt_mem C hC
  rw [← hasDirichletDensity_inter_degreeOnePrimes_iff ℚ] at hdens
  haveI : Nonempty C := ⟨⟨τ, IsConj.refl τ⟩⟩
  have hpos : (0 : ℝ) < Nat.card C / Nat.card (L ≃ₐ[K] L) :=
    div_pos (Nat.cast_pos.2 Nat.card_pos) (Nat.cast_pos.2 Nat.card_pos)
  obtain ⟨v, ⟨hvA, hv1⟩, hvS⟩ :
      (({v : HeightOneSpectrum (𝓞 K) | ∀ w : HeightOneSpectrum (𝓞 L),
        w.asIdeal.LiesOver v.asIdeal → w.asIdeal.ramificationIdx (𝓞 K) = 1 ∧
          arithFrobAt (𝓞 K) (L ≃ₐ[K] L) w.asIdeal ∈ C} ∩ degreeOnePrimes ℚ K) \ S).Nonempty := by
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty, Set.diff_eq_empty] at hne
    have h0 := hasDirichletDensity_zero_of_finite (hS.subset hne)
    have := hdens.dirichletDensity_eq.symm.trans h0.dirichletDensity_eq
    linarith
  obtain ⟨⟨w, hw⟩⟩ := nonempty_placesOver L v
  obtain ⟨c, hc⟩ := isConj_iff.1 (hvA w hw).2
  have e := key v hvS hv1 w hw
  rw [← hc] at e
  have conj : ∀ f : (L ≃ₐ[K] L) →* ClassGroup (𝓞 K), f (c * τ * c⁻¹) = f τ := fun f ↦ by
    rw [map_mul, map_mul, map_inv, mul_comm (f c), mul_inv_cancel_right]
  rwa [conj, conj] at e
end GroundTheory.Global.Elliptic
