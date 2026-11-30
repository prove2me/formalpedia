-- Prove2me | solution 1 for GlobalTheory.T.metric_determined_by_curvature_zero_section
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T17:32:58.020185+00:00
-- url     : https://prove2.me/submissions/9b0263ef-0388-4af5-8d79-59e14d1bda82

import Mathlib
import Definitions.hex_89.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MetricDeterminedByCurvatureZeroSection
import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_cb.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MetricDeterminedByCurvatureZeroSectionStatement
import Theorems.hex_7e.hex_b8.Thm_GlobalTheory_MetricUniq_metric_eq_of_ddc_eq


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
theorem _root_.solution : ∀ {g : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {B : Set E} {τ : E → Matrix (Fin g) (Fin g) ℂ}, IsPeriodMap B τ → ∀ (j : Fl g → Pt E g → ℂ) (h₁ h₂ : Pt E g → ℝ), IsMetric B τ (stdLat g) j h₁ → IsMetric B τ (stdLat g) j h₂ → (∀ P ∈ cov B g, ∀ v w : Pt E g, ddc (fun Q => Real.log (h₁ Q)) P v w = ddc (fun Q => Real.log (h₂ Q)) P v w) → (∀ b ∈ B, h₁ (zeroSec g b) = h₂ (zeroSec g b)) → Set.EqOn h₁ h₂ (cov B g) := by
  first | exact @GlobalTheory.MetricUniq.metric_eq_of_ddc_eq | exact GlobalTheory.MetricUniq.metric_eq_of_ddc_eq | (intros; apply GlobalTheory.MetricUniq.metric_eq_of_ddc_eq <;> assumption)
end _root_.GlobalTheory.T
