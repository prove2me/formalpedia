-- Prove2me | solution 1 for Formalism.MainNotions.S.Pv.Frames.tT_mulVec_fvec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T21:58:34.383136+00:00
-- url     : https://prove2.me/submissions/cd9e856e-2f09-47ba-9ca1-4414d47f98e8

import Definitions.hex_5f.hex_a0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_BigCellConjI
import Definitions.hex_83.hex_ba.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LeadMinorK
import Definitions.hex_ca.hex_6b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_FramesPt
import Theorems.hex_3f.hex_67.Thm_Formalism_MainNotions_S_Pv_Frames_tT_mulVec_bvec
import Theorems.hex_df.hex_8d.Thm_Formalism_MainNotions_S_Pv_Frames_dT_eI
import Theorems.hex_af.hex_36.Thm_Formalism_MainNotions_S_Pv_Frames_tT_mulVec_Wb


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
theorem _root_.solution {k r : ℕ} {z : Fin (2 * r + k + 1) → ℂ} (hz : inWb k r z) (a : Fin (r + 1)) :
    tT k r *ᵥ fvec k r z a = Complex.I ^ a.val • fvec k r z a := by
  unfold fvec
  split_ifs with h
  · rw [tT_mulVec_bvec, dT_eI]
  · rw [tT_mulVec_Wb hz]
    have : a.val = r := by have := a.isLt; omega
    rw [this]
end Formalism.MainNotions.S.Pv.Frames
