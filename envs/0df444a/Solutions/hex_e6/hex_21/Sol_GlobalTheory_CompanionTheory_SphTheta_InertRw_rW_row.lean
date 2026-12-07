-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SphTheta.InertRw.rW_row
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:23:07.211362+00:00
-- url     : https://prove2.me/submissions/9524314b-91fc-424e-812b-756e70d91cf5

import Mathlib
import Definitions.hex_df.hex_ed.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntInd
import Definitions.hex_66.hex_80.Def_GroundTheory_LocalFields_QuadraticAbelian_WeilRepQuadratic
import Definitions.hex_81.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralSubst
import Theorems.hex_1d.hex_e2.Thm_GlobalTheory_CompanionTheory_SphTheta_InertRw_intInd_conj
import Theorems.hex_50.hex_f1.Thm_GlobalTheory_CompanionTheory_SphTheta_InertRw_rW_of_ne
import Theorems.hex_34.hex_cf.Thm_GlobalTheory_CompanionTheory_SphTheta_InertRw_rW_of_eq
import Theorems.hex_c5.hex_cc.Thm_GroundTheory_Automorphic_Measures_modulus_ne_zero
import Theorems.hex_ea.hex_90.Thm_GroundTheory_LocalField_FiltrationCocycleLiftCriterion_WeilRep_norm_algebraMap_eq_sq
import Theorems.hex_c1.hex_07.Thm_GroundTheory_LocalField_modulus_inv
import Theorems.hex_25.hex_2d.Thm_GroundTheory_LocalField_modulus_le_one_iff
import Theorems.hex_55.hex_9d.Thm_GroundTheory_LocalField_modulus_mul
import Theorems.hex_91.hex_ee.Thm_GroundTheory_LocalField_modulus_ne_zero
import Theorems.hex_9e.hex_d3.Thm_GroundTheory_LocalField_modulus_pos
import Theorems.hex_b5.hex_fe.Thm_GroundTheory_LocalField_modulus_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.LocalField.modulus_zero



set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3 GlobalTheory.CompanionTheory.SphTheta
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Global.AdicLiesOver
open scoped ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SphTheta GlobalTheory.CompanionTheory.SphTheta.InertRw
open GroundTheory.LocalField.FiltrationCocycleLiftCriterion.WeilRep
open Ad3.K.GL2LocalData (nsg rW)
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {E : Type} [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra F E] [ValuativeExtension F E] [FiniteDimensional F E] [Algebra.IsSeparable F E]
  [Fact (Module.finrank F E = 2)]
variable [MeasurableSpace E] [BorelSpace E]
variable (μ : Measure E) [μ.IsAddHaarMeasure] (χ : AddChar F Circle) (σ : E ≃ₐ[F] E)
namespace GlobalTheory.CompanionTheory.SphTheta.InertRw
theorem _root_.solution (hm : ∀ x y : F, x ≠ 0 → y ≠ 0 → nsg E (x * y) = nsg E x * nsg E y)
    (hs : ∀ x : F, x ≠ 0 → nsg E x * nsg E x = 1) (hn1 : nsg E (-1 : F) = 1)
    (hint : ∀ (δ : F) (y : E),
      (δ ∈ 𝒪[F] → ∫ u : E, (χ (δ * Algebra.norm F u - Algebra.trace F E (y * u)) : ℂ) * intInd u ∂μ
        = intInd y) ∧
      (δ ∉ 𝒪[F] → ∫ u : E, (χ (δ * Algebra.norm F u - Algebra.trace F E (y * u)) : ℂ) * intInd u ∂μ
        = nsg E δ * (((modulus δ : ℝ)⁻¹ : ℝ) : ℂ) * (χ (-(Algebra.norm F y) / δ) : ℂ)
          * intInd (y * algebraMap F E δ⁻¹)))
    (g : GL (Fin 2) F) (t : Eˣ) (hdet : Algebra.norm F (t : E) = (g.val).det) :
    rW χ σ μ 1 (g.val 0 0 / (g.val).det) (g.val 0 1) (g.val 1 0 / (g.val).det) (g.val 1 1)
        (fun x => intInd (x * (t : E))) 1
      = (((modulus (mRow g) : ℝ)⁻¹ : ℝ) : ℂ) * nsg E (mRow g) * (χ (xRow g) : ℂ)
        * intInd ((t : E) * algebraMap F E (mRow g)⁻¹) := by
  have hD : Algebra.norm F (t : E) ≠ 0 := Algebra.norm_ne_zero_iff.2 t.ne_zero
  have hdet2 : Algebra.norm F (t : E)
      = g.val 0 0 * g.val 1 1 - g.val 0 1 * g.val 1 0 := by
    rw [hdet, Matrix.det_fin_two]
  rw [← hdet]
  unfold mRow xRow
  generalize g.val 0 0 = a at *
  generalize g.val 0 1 = b at *
  generalize g.val 1 0 = c at *
  generalize g.val 1 1 = d at *
  by_cases hc : c = 0
  · subst hc
    have hdet3 : Algebra.norm F (t : E) = a * d := by rw [hdet2]; ring
    have ha : a ≠ 0 := fun h => hD (by rw [hdet3, h, zero_mul])
    have hd : d ≠ 0 := fun h => hD (by rw [hdet3, h, mul_zero])
    have hlt : modulus (0 : F) < modulus d := by
      rw [modulus_zero]
      exact modulus_pos hd
    rw [if_pos hlt, if_pos hlt]
    exact rW_of_eq μ χ σ hm hs a b d ha hd t hdet3
  rw [rW_of_ne μ χ σ hm hs hn1 a b c d hc t]
  have hcr : (modulus c : ℝ) ≠ 0 := by exact_mod_cast modulus_ne_zero hc
  by_cases hlt : modulus c < modulus d
  · have hd : d ≠ 0 := by
      rintro rfl
      rw [modulus_zero] at hlt
      exact not_lt_zero hlt
    have hdr : (modulus d : ℝ) ≠ 0 := by exact_mod_cast modulus_ne_zero hd
    have hδ : d / c ∉ 𝒪[F] := by
      rw [← modulus_le_one_iff, div_eq_mul_inv, modulus_mul, modulus_inv, not_le]
      rw [← div_eq_mul_inv]
      exact (one_lt_div (modulus_pos hc)).2 hlt
    have hδ0 : d / c ≠ 0 := div_ne_zero hd hc
    rw [if_pos hlt, if_pos hlt, (hint _ _).2 hδ]
    have hNy : Algebra.norm F (conj F E (t : E) * algebraMap F E c⁻¹)
        = Algebra.norm F (t : E) * c⁻¹ ^ 2 := by
      rw [map_mul, norm_conj, norm_algebraMap_eq_sq]
    have hyδ : conj F E (t : E) * algebraMap F E c⁻¹ * algebraMap F E (d / c)⁻¹
        = conj F E ((t : E) * algebraMap F E d⁻¹) := by
      have h : algebraMap F E c⁻¹ * algebraMap F E (d / c)⁻¹ = algebraMap F E d⁻¹ := by
        rw [← map_mul]
        congr 1
        field_simp
      rw [mul_assoc, h, map_mul, conj_algebraMap]
    have hχ : (χ (a / c) : ℂ) * (χ (-(Algebra.norm F (conj F E (t : E) * algebraMap F E c⁻¹)) / (d / c)) : ℂ)
        = (χ (b / d) : ℂ) := by
      rw [← Circle.coe_mul, ← AddChar.map_add_eq_mul]
      congr 2
      rw [hNy, hdet2]
      field_simp
      ring
    have hnsg : nsg E c * nsg E (d / c) = nsg E d := by
      rw [← hm _ _ hc hδ0]
      congr 1
      field_simp
    have hmod : (((modulus c : ℝ)⁻¹ : ℝ) : ℂ) * (((modulus (d / c) : ℝ)⁻¹ : ℝ) : ℂ)
        = (((modulus d : ℝ)⁻¹ : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul]
      congr 1
      rw [div_eq_mul_inv, modulus_mul, modulus_inv]
      push_cast
      field_simp
    rw [hyδ, intInd_conj, ← hχ, ← hnsg, ← hmod]
    ring
  · have hδ : d / c ∈ 𝒪[F] := by
      rw [← modulus_le_one_iff, div_eq_mul_inv, modulus_mul, modulus_inv, ← div_eq_mul_inv]
      exact (div_le_one (modulus_pos hc)).2 (not_lt.1 hlt)
    rw [if_neg hlt, if_neg hlt, (hint _ _).1 hδ]
    have hy : conj F E (t : E) * algebraMap F E c⁻¹ = conj F E ((t : E) * algebraMap F E c⁻¹) := by
      rw [map_mul, conj_algebraMap]
    rw [hy, intInd_conj]
    ring
end GlobalTheory.CompanionTheory.SphTheta.InertRw
