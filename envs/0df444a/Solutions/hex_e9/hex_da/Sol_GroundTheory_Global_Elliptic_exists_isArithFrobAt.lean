-- Prove2me | solution 1 for GroundTheory.Global.Elliptic.exists_isArithFrobAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T07:58:02.597466+00:00
-- url     : https://prove2.me/submissions/c7aecfce-ab4f-41ea-b7ed-7b72cf1fde66

import Mathlib
import Definitions.hex_15.hex_31.Def_GroundTheory_GlobalFields_ComplexMultiplication_HilbertClassFieldArtin
import Definitions.hex_e1.hex_b5.Def_GroundTheory_GlobalFields_ComplexMultiplication_AutCFixed
import Definitions.hex_e3.hex_af.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_Supersingular
import Definitions.hex_4e.hex_b9.Def_GroundTheory_GlobalFields_ComplexMultiplication_MainTheoremFields
import Theorems.hex_37.hex_50.Thm_GroundTheory_Global_InfinitePlace_nonempty_placesOver
import Theorems.hex_ee.hex_6b.Thm_GroundTheory_Global_hasDirichletDensity_inter_degreeOnePrimes_iff
import Theorems.hex_4f.hex_46.Thm_GroundTheory_Global_hasDirichletDensity_setOf_arithFrobAt_mem
import Theorems.hex_a0.hex_44.Thm_GroundTheory_Global_hasDirichletDensity_zero_of_finite
import Theorems.hex_4b.hex_6c.Thm_GroundTheory_Global_nonempty_placesOver
import Theorems.hex_47.hex_11.Thm_GroundTheory_Global_under_smul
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
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Global
open GroundTheory.Global.Elliptic
noncomputable section
open NumberField IsDedekindDomain WeierstrassCurve WeierstrassCurve.Affine GroundTheory.Arith.Abelian
open scoped Pointwise
variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
namespace GroundTheory.Global.Elliptic
theorem _root_.solution (L : IntermediateField K ℂ) [FiniteDimensional K L] [IsGalois K L]
    (τ : L ≃ₐ[K] L) {S : Set (HeightOneSpectrum (𝓞 K))} (hS : S.Finite) :
    ∃ v : HeightOneSpectrum (𝓞 K), v ∉ S ∧ v ∈ degreeOnePrimes ℚ K ∧
      ∃ w : HeightOneSpectrum (𝓞 L), w.asIdeal.LiesOver v.asIdeal ∧
        w.asIdeal.ramificationIdx (𝓞 K) = 1 ∧ IsArithFrobAt (𝓞 K) τ w.asIdeal := by
  classical
  have : NumberField L := NumberField.of_module_finite K L
  set C : Set (L ≃ₐ[K] L) := {ρ | IsConj τ ρ}
  have hC : ∀ σ ∈ C, ∀ ρ : L ≃ₐ[K] L, ρ * σ * ρ⁻¹ ∈ C := fun σ hσ ρ ↦
    IsConj.trans hσ (isConj_iff.2 ⟨ρ, rfl⟩)
  have hdens := hasDirichletDensity_setOf_arithFrobAt_mem C hC
  rw [← hasDirichletDensity_inter_degreeOnePrimes_iff ℚ] at hdens
  have : Nonempty C := ⟨⟨τ, IsConj.refl τ⟩⟩
  have hpos : (0 : ℝ) < Nat.card C / Nat.card (L ≃ₐ[K] L) :=
    div_pos (Nat.cast_pos.2 Nat.card_pos) (Nat.cast_pos.2 Nat.card_pos)
  obtain ⟨v, ⟨hvA, hv1⟩, hvS⟩ :
      (({v : HeightOneSpectrum (𝓞 K) | ∀ w : HeightOneSpectrum (𝓞 L),
        w.asIdeal.LiesOver v.asIdeal → w.asIdeal.ramificationIdx (𝓞 K) = 1 ∧
          arithFrobAt (𝓞 K) (L ≃ₐ[K] L) w.asIdeal ∈ C} ∩ degreeOnePrimes ℚ K) \ S).Nonempty := by
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hne
    have h0 := hasDirichletDensity_zero_of_finite (hS.subset hne)
    have := hdens.dirichletDensity_eq.symm.trans h0.dirichletDensity_eq
    linarith
  obtain ⟨⟨w, hw⟩⟩ := nonempty_placesOver L v
  obtain ⟨c, hc⟩ := isConj_iff.1 (hvA w hw).2
  have hfrob : IsArithFrobAt (𝓞 K) (c * τ * c⁻¹) w.asIdeal := by
    rw [hc]
    exact IsArithFrobAt.arithFrobAt (𝓞 K) (L ≃ₐ[K] L) w.asIdeal
  set w' : HeightOneSpectrum (𝓞 L) := ⟨c⁻¹ • w.asIdeal, Ideal.IsPrime.smul c⁻¹, fun h ↦ w.ne_bot (by
    rw [← smul_inv_smul c w.asIdeal, h, Ideal.smul_bot])⟩
  have hw' : w'.asIdeal.LiesOver v.asIdeal :=
    ⟨(hw.over).trans (Ideal.under_smul (𝓞 K) w.asIdeal c⁻¹).symm⟩
  refine ⟨v, hvS, hv1, w', hw', (hvA w' hw').1, ?_⟩
  have := hfrob.conj c⁻¹
  have e : c⁻¹ * (c * τ * c⁻¹) * c⁻¹⁻¹ = τ := by group
  rw [e] at this
  exact this
end GroundTheory.Global.Elliptic
