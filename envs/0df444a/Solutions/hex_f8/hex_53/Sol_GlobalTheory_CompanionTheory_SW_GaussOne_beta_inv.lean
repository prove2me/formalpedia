-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SW.GaussOne.beta_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-24T13:18:53.465833+00:00
-- url     : https://prove2.me/submissions/d349a895-fd7b-44ec-9b5e-3004b0db02de

import Mathlib
import Definitions.hex_48.hex_97.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_CountData
import Definitions.hex_7a.hex_8b.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_SimultaneousNormalFormMajorant
import Definitions.hex_87.hex_36.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_RealGaussianFourierTransform
import Theorems.hex_28.hex_a7.Thm_GlobalTheory_CompanionTheory_SW_GaussOne_beta_one
import Theorems.hex_14.hex_f1.Thm_GlobalTheory_CompanionTheory_SW_GaussOne_beta_neg_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Topology GlobalTheory.CompanionTheory.SW.Core
open scoped ENNReal NNReal MatrixGroups
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.GaussOne
namespace GlobalTheory.CompanionTheory.SW.GaussOne
theorem _root_.solution {τ : ℂ} (hτ : τ ≠ 0) {e : ℝ} (he : e = 1 ∨ e = -1) :
    beta (-τ⁻¹) e = (beta τ e)⁻¹ := by
  have hc : (starRingEnd ℂ) τ ≠ 0 := by simpa using hτ
  rcases he with rfl | rfl
  · rw [beta_one, beta_one]
    apply eq_inv_of_mul_eq_one_left
    field_simp
    simp
  · rw [beta_neg_one, beta_neg_one]
    apply eq_inv_of_mul_eq_one_left
    simp only [map_neg, map_inv₀]
    field_simp
    simp
end GlobalTheory.CompanionTheory.SW.GaussOne
