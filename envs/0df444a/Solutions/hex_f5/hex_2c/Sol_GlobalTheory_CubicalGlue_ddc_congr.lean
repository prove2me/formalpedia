-- Prove2me | solution 1 for GlobalTheory.CubicalGlue.ddc_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T11:35:23.761771+00:00
-- url     : https://prove2.me/submissions/e918efbd-906c-47ac-ac20-677e7081e283

import Mathlib
import Definitions.hex_cb.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MetricDeterminedByCurvatureZeroSectionStatement
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_be.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CubicalMetricLocalToGlobal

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
noncomputable section
open GlobalTheory GlobalTheory.CubicalGlue
variable {g : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
namespace GlobalTheory.CubicalGlue
theorem _root_.solution {u u' : Pt E g → ℝ} {P : Pt E g} (h : u =ᶠ[nhds P] u') :
    ddc u P = ddc u' P := by
  have h1 : fderiv ℝ u =ᶠ[nhds P] fderiv ℝ u' := h.fderiv
  have h2 : ∀ v : Pt E g, (fun Q => fderiv ℝ u Q (Complex.I • v)) =ᶠ[nhds P]
      (fun Q => fderiv ℝ u' Q (Complex.I • v)) := fun v => h1.mono fun Q hQ => by simp only [hQ]
  funext v w
  unfold ddc
  rw [(h2 v).fderiv_eq, (h2 w).fderiv_eq]
end GlobalTheory.CubicalGlue
