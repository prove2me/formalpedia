-- Prove2me | solution 1 for Formalism.MainNotions.LeviCoordinates.pj_Q_diag
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T05:05:41.212729+00:00
-- url     : https://prove2.me/submissions/659f8ed3-ff20-40dd-a955-29eed5dc973f

import Definitions.hex_b0.hex_11.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_PjFdegAllPos
import Definitions.hex_31.hex_c9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_SchurRelationAddSecond
import Theorems.hex_2d.hex_ac.Thm_Formalism_MainNotions_BridgeLemma_mul_star_eq
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LeviCoordinates
open MeasureTheory NumberField Matrix Finset
open scoped InnerProductSpace ComplexOrder ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData Formalism.MainNotions.BridgeLemma
variable {G : Type} [MeasurableSpace G] (μ : Measure G) {Hs : Type} [NormedAddCommGroup Hs] [InnerProductSpace ℂ Hs]
  (σ : G → (Hs →L[ℂ] Hs)) (d : ℝ)
variable {μ σ d}
namespace Formalism.MainNotions.LeviCoordinates
theorem _root_.solution {x y : Hs} (h : pj_Q μ σ d x y x y) :
    Integrable (fun g => ‖⟪y, σ g x⟫_ℂ‖ ^ 2) μ ∧ ∫ g, ‖⟪y, σ g x⟫_ℂ‖ ^ 2 ∂μ = ‖x‖ ^ 2 * ‖y‖ ^ 2 / d := by
  obtain ⟨hi, he⟩ := h
  have hfun : (fun g => ⟪y, σ g x⟫_ℂ * star ⟪y, σ g x⟫_ℂ) = fun g => ((‖⟪y, σ g x⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
    funext g
    exact mul_star_eq _
  rw [hfun] at hi he
  refine ⟨hi.re.congr (Filter.Eventually.of_forall fun g => Complex.ofReal_re _), ?_⟩
  rw [integral_complex_ofReal] at he
  have h2 : ((∫ g, ‖⟪y, σ g x⟫_ℂ‖ ^ 2 ∂μ : ℝ) : ℂ) = ((‖x‖ ^ 2 * ‖y‖ ^ 2 / d : ℝ) : ℂ) := by
    rw [he, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K]
    push_cast
    rfl
  exact_mod_cast h2
end Formalism.MainNotions.LeviCoordinates
