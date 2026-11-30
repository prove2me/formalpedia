-- Prove2me | solution 1 for GlobalTheory.T.superconnection_wedge_anticommute
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T02:20:46.556386+00:00
-- url     : https://prove2.me/submissions/4d05a3c9-603c-46fc-a877-229dd87526ad

import Mathlib
import Definitions.hex_68.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnectionWedgeAnticommute
import Mathlib
import Definitions.hex_d0.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameAtApply
import Definitions.hex_66.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAddVectorScalar
import Definitions.hex_01.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DBaseApply
import Definitions.hex_8c.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnectionWedgeAnticommuteStatement
import Theorems.hex_1b.hex_46.Thm_GlobalTheory_TorsionForm_WedgeBase_superconn_wedge


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Set Filter Topology GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Gauge GlobalTheory.TorsionForm.Fibrewise
open scoped ContDiff
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g n : ℕ} (τ : E → Matrix (Fin g) (Fin g) ℂ) (h : Pt E g → ℝ) (β : Fin n → E) (u : ℝ) (k : Fin (n + n + g)) (r : Pt E g → Ext (n + n + g)) (P : Pt E g), (∀ a, k ≠ dzb n a) → DifferentiableAt ℝ r P → superconn τ h β u (fun Q => wedge k (r Q)) P = -wedge k (superconn τ h β u r P) := by
  first | exact @GlobalTheory.TorsionForm.WedgeBase.superconn_wedge | exact GlobalTheory.TorsionForm.WedgeBase.superconn_wedge | (intros; apply GlobalTheory.TorsionForm.WedgeBase.superconn_wedge <;> assumption)
end _root_.GlobalTheory.T
