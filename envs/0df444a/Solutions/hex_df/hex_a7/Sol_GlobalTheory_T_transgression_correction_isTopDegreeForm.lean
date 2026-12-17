-- Prove2me | solution 1 for GlobalTheory.T.transgression_correction_isTopDegreeForm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T17:30:16.84671+00:00
-- url     : https://prove2.me/submissions/f5edc114-ef45-42de-b61d-3ff0c3f1b10f

import Mathlib
import Definitions.hex_6e.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TransgressionCorrectionIsTopDegreeForm
import Definitions.hex_65.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EndValuedForm11Coeffs
import Definitions.hex_d0.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TransgressionCorrectionIsTopDegreeFormStatement
import Theorems.hex_a4.hex_1e.Thm_GlobalTheory_GoodTop_isTopForm_corrDens
import Theorems.hex_e1.hex_c9.Thm_ReciprocityTheory_ChartRestriction_G_I2_dim


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.CxPts GlobalTheory.ChartGlue GlobalTheory.FlagBundle GlobalTheory.HermFrame GlobalTheory.GoodMetric GlobalTheory.GoodTop
open ReciprocityTheory.L2DbarEstimates (V)
open scoped ContDiff Matrix
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {F : Type} [Field F] {σ : F →+* ℂ} {X : Var F} {m : ℕ} (E : Fr (ratOf X) (fun _ : Unit => m) 0) (O : X.X.Opens) (H H₀ : Mat (fun _ : Unit => m) X.Fn → CxPts X.str σ → Mat (fun _ : Unit => m) ℂ), IsMetricOn E O H → IsMetricOn E ⊤ H₀ → ∀ {ρ : CxPts X.str σ → ℝ}, (∀ y, CInfAt ρ y) → IsTopForm (fun c : AlgChart X.str σ X.dim => c.e) (corrDens E H₀ H ρ) (ptsIn X.str σ O) := by
  first | exact @GlobalTheory.GoodTop.isTopForm_corrDens | exact GlobalTheory.GoodTop.isTopForm_corrDens | (intros; apply GlobalTheory.GoodTop.isTopForm_corrDens <;> assumption)
end _root_.GlobalTheory.T
