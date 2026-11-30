-- Prove2me | solution 1 for GlobalTheory.T.theta_metric_chern_flat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T14:34:10.505138+00:00
-- url     : https://prove2.me/submissions/16af8115-0b2b-4034-bf44-b57e9ea865f6

import Mathlib
import Definitions.hex_17.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaMetricChernFlat
import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_4f.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaMetricChernFlatStatement
import Theorems.hex_b1.hex_b7.Thm_GlobalTheory_ThetaMet_isMetric_chernIsFlat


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
  first | exact @GlobalTheory.ThetaMet.isMetric_chernIsFlat | exact GlobalTheory.ThetaMet.isMetric_chernIsFlat | (intros; apply GlobalTheory.ThetaMet.isMetric_chernIsFlat <;> assumption)
end _root_.GlobalTheory.T
