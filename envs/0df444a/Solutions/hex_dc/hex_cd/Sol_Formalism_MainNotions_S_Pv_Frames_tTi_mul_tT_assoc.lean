-- Prove2me | solution 1 for Formalism.MainNotions.S.Pv.Frames.tTi_mul_tT_assoc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T21:47:48.483152+00:00
-- url     : https://prove2.me/submissions/776ca2dd-c15e-456f-b8a5-14faf4c055ce

import Definitions.hex_fc.hex_18.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_FramesMeas
import Definitions.hex_ca.hex_6b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_FramesPt
import Definitions.hex_e6.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_FramesTurn
import Theorems.hex_e4.hex_68.Thm_Formalism_MainNotions_S_Pv_Frames_tTi_mul_tT


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Pv Formalism.MainNotions.S.Pv.Frames
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.MainNotions.FrameBoundFromBesselTorus
variable {k r : ℕ}
namespace Formalism.MainNotions.S.Pv.Frames
theorem _root_.solution (M : Mx k r) : tTi k r * (tT k r * M) = M := by
  rw [← Matrix.mul_assoc, tTi_mul_tT, Matrix.one_mul]
end Formalism.MainNotions.S.Pv.Frames
