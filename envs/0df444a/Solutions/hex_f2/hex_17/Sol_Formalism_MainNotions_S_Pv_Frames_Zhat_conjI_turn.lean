-- Prove2me | solution 1 for Formalism.MainNotions.S.Pv.Frames.Zhat_conjI_turn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T22:29:23.469128+00:00
-- url     : https://prove2.me/submissions/3f01d97e-5cca-42dc-b64a-5fa01d63d327

import Definitions.hex_5f.hex_a0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_BigCellConjI
import Definitions.hex_83.hex_ba.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LeadMinorK
import Definitions.hex_ca.hex_6b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_FramesPt
import Theorems.hex_e1.hex_5a.Thm_Formalism_MainNotions_S_Pv_Frames_ptMat_turnPt
import Theorems.hex_4a.hex_68.Thm_Formalism_MainNotions_S_Pv_Frames_Zhat_conjI
import Theorems.hex_15.hex_28.Thm_Formalism_MainNotions_S_Pv_Frames_phase_id
import Theorems.hex_7c.hex_e0.Thm_Formalism_MainNotions_S_Pv_Frames_ZhatO_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Pv Formalism.MainNotions.S.Pv.Frames
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB
namespace Formalism.MainNotions.S.Pv.Frames
theorem _root_.solution {k r : ℕ} {z z' : Fin (2 * r + k + 1) → ℂ} (hz : inWb k r z) (hz' : inWb k r z')
    {g : Mx k r} {p : Point ℂ (r + 1)} (h : ZhatO k r z z' g = ptMat p) :
    Zhat k r z z' (tTi k r * g * tT k r) = ptMat (turnPt p) := by
  ext a b
  rw [Zhat_conjI hz hz', ZhatO_eq, h, ptMat_turnPt, ← phase_id r a.val b.val (by have := b.isLt; omega)]
  ring
end Formalism.MainNotions.S.Pv.Frames
