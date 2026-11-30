-- Prove2me | solution 1 for GlobalTheory.T.chernIsFlat_exp_neg_im_quadratic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T15:05:36.513589+00:00
-- url     : https://prove2.me/submissions/0630d3ea-f290-47e1-a6da-a41643ab9cc0

import Mathlib
import Definitions.hex_ac.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaMetricIsMetricChernFlat
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_43.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaMetricChernFlatAltBis
import Theorems.hex_cb.hex_b1.Thm_GlobalTheory_thetaMetric_isMetric_chernFlat


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {g : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {B : Set E} {τ : E → Matrix (Fin g) (Fin g) ℂ}, IsPeriodMap B τ → IsMetric B τ (stdLat g) (fun l P => Complex.exp (2 * π * Complex.I * thetaExp (τ P.1) l P.2)) (fun P : Pt E g => Real.exp (-2 * π * ((fun i => (P.2 i).im) ⬝ᵥ ((((τ P.1).map Complex.im)⁻¹) *ᵥ fun i => (P.2 i).im)))) ∧ ChernIsFlat B τ (fun P : Pt E g => Real.exp (-2 * π * ((fun i => (P.2 i).im) ⬝ᵥ ((((τ P.1).map Complex.im)⁻¹) *ᵥ fun i => (P.2 i).im)))) := by
  first | exact @GlobalTheory.thetaMetric_isMetric_chernFlat | exact GlobalTheory.thetaMetric_isMetric_chernFlat | (intros; apply GlobalTheory.thetaMetric_isMetric_chernFlat <;> assumption)
end _root_.GlobalTheory.T
