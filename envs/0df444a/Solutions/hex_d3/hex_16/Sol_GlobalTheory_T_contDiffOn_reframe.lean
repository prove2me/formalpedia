-- Prove2me | solution 1 for GlobalTheory.T.contDiffOn_reframe
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T01:34:11.152149+00:00
-- url     : https://prove2.me/submissions/999a6659-8e4a-4b22-905c-9003e4afb811

import Mathlib
import Definitions.hex_8f.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffOnReframe
import Mathlib
import Definitions.hex_d0.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameAtApply
import Definitions.hex_66.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAddVectorScalar
import Definitions.hex_0d.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffOnReframeStatement
import Theorems.hex_f8.hex_47.Thm_GlobalTheory_ReframeSmooth_reframe_contDiffOn


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Set Filter Topology GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Gauge
open scoped ContDiff
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {g : ℕ} (B : Set E) (τ : E → Matrix (Fin g) (Fin g) ℂ) (γ : Sp g), IsPeriodMap B τ → IsPeriodMap B (fun b => moeb γ (τ b)) → ContDiffOn ℝ ∞ (reframe τ γ) (cov B g) := by
  first | exact @GlobalTheory.ReframeSmooth.reframe_contDiffOn | exact GlobalTheory.ReframeSmooth.reframe_contDiffOn | (intros; apply GlobalTheory.ReframeSmooth.reframe_contDiffOn <;> assumption)
end _root_.GlobalTheory.T
