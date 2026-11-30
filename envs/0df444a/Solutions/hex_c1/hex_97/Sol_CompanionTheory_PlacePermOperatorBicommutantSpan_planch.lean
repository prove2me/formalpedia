-- Prove2me | solution 1 for CompanionTheory.PlacePermOperatorBicommutantSpan.planch
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-23T10:06:42.683115+00:00
-- url     : https://prove2.me/submissions/c34cdf84-6190-4c15-aed7-d7475c20af19

import Definitions.hex_48.hex_97.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_CountData
import Definitions.hex_1d.hex_1f.Def_CompanionTheory_AutomorphicTheory_ThetaDilations_IsOpenCoset
import Theorems.hex_63.hex_ab.Thm_CompanionTheory_PlacePermOperatorBicommutantSpan_chi_cont
import Theorems.hex_58.hex_5f.Thm_CompanionTheory_PlacePermOperatorBicommutantSpan_sb_int
import Theorems.hex_5c.hex_d5.Thm_CompanionTheory_PlacePermOperatorBicommutantSpan_fou_sb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Topology Set
open scoped ENNReal ComplexConjugate
noncomputable section
open CompanionTheory CompanionTheory.PlacePermOperatorBicommutantSpan
open GlobalTheory.CompanionTheory.SW.Core
variable {V : Type} [AddCommGroup V] [TopologicalSpace V]
variable [MeasurableSpace V] {χ : V → V → ℂ} {μ : Measure V}
variable (h : NADual V χ μ)
include h
namespace CompanionTheory.PlacePermOperatorBicommutantSpan
theorem _root_.solution {φ : V → ℂ} (hφ : SB φ) : ∫ y, ‖fou χ μ φ y‖ ^ 2 ∂μ = ∫ x, ‖φ x‖ ^ 2 ∂μ := by
  have hh := h
  obtain ⟨_, _, _, _, _, _, -⟩ := hh
  obtain ⟨hF, hinv⟩ := fou_sb h hφ
  have hc : Integrable (fun x => conj (φ x)) μ := (Complex.conjCLE : ℂ →L[ℝ] ℂ).integrable_comp (sb_int h hφ)
  have hint : Integrable (Function.uncurry fun y x => fou χ μ φ y * conj (φ x) * χ y (-x)) (μ.prod μ) :=
    ((sb_int h hF).mul_prod hc).mul_bdd (c := 1)
      ((chi_cont h).comp (continuous_fst.prodMk continuous_snd.neg)).aestronglyMeasurable
      (ae_of_all _ fun p => (chi_norm h _ _).le)
  have e := integral_integral_swap hint
  have e1 : ∀ y, ∫ x, fou χ μ φ y * conj (φ x) * χ y (-x) ∂μ = ((‖fou χ μ φ y‖ ^ 2 : ℝ) : ℂ) := fun y => by
    simp only [mul_assoc, integral_const_mul]
    rw [Complex.ofReal_pow, ← Complex.mul_conj', fou, ← integral_conj]
    congr 2
    funext x
    rw [map_mul, chi_sym h y, chi_neg h]
  have e2 : ∀ x, ∫ y, fou χ μ φ y * conj (φ x) * χ y (-x) ∂μ = ((‖φ x‖ ^ 2 : ℝ) : ℂ) := fun x => by
    have := hinv (-x)
    rw [neg_neg, fou] at this
    simp only [mul_right_comm _ (conj (φ x)), integral_mul_const]
    rw [this, Complex.ofReal_pow, Complex.mul_conj']
  simp only [e1, e2, integral_ofReal] at e
  exact_mod_cast e
end CompanionTheory.PlacePermOperatorBicommutantSpan
