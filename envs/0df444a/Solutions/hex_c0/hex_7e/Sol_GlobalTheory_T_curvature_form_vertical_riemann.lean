-- Prove2me | solution 1 for GlobalTheory.T.curvature_form_vertical_riemann
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T12:33:47.862851+00:00
-- url     : https://prove2.me/submissions/0dd9fb9f-9912-467e-8033-1d8bbc698a33

import Mathlib
import Definitions.hex_b8.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CurvatureFormVerticalRiemann
import Mathlib
import Definitions.hex_9c.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarEqZeroOfHolomorphic
import Definitions.hex_da.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CurvatureFormVerticalRiemannStatement
import Theorems.hex_81.hex_97.Thm_GlobalTheory_TorsionForm_FlatAcyc_curvature_vertical


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.FlatAcyc
open scoped Real ContDiff
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g : ℕ} {B : Set E}
    {τ : E → Matrix (Fin g) (Fin g) ℂ} (hτ : IsPeriodMap B τ) {b : E} (hb : b ∈ B)
    (z v w : Fin g → ℂ),
    om0 τ (b, z) ![(0, v), (0, w)] = riem (flatOf (τ b) v) (flatOf (τ b) w) := by
  first | exact @GlobalTheory.TorsionForm.FlatAcyc.curvature_vertical | exact GlobalTheory.TorsionForm.FlatAcyc.curvature_vertical | (intros; apply GlobalTheory.TorsionForm.FlatAcyc.curvature_vertical <;> assumption)
end _root_.GlobalTheory.T
