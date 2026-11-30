-- Prove2me | solution 1 for Formalism.MainNotions.S.Pv.Frames.dT_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T06:15:49.188794+00:00
-- url     : https://prove2.me/submissions/5dad74ef-1c55-4d8c-bfae-9b54e4b621c0

import Definitions.hex_2e.hex_ed.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RootMeasBig
import Definitions.hex_24.hex_52.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_FramesTor
import Theorems.hex_a8.hex_3e.Thm_Formalism_MainNotions_S_Pv_Frames_I_pow_unit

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
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S
namespace Formalism.MainNotions.S.Pv.Frames
theorem _root_.solution {k r : ℕ} (i : Fin (2 * r + k + 1)) : star (dT k r i) * dT k r i = 1 := by
  unfold dT
  split_ifs <;> exact I_pow_unit _
end Formalism.MainNotions.S.Pv.Frames
