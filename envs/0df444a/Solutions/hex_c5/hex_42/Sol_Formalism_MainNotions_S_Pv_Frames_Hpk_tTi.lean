-- Prove2me | solution 1 for Formalism.MainNotions.S.Pv.Frames.Hpk_tTi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T15:45:31.768365+00:00
-- url     : https://prove2.me/submissions/334e53b0-e956-4c47-aaad-9740226d59ba

import Definitions.hex_5f.hex_a0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_BigCellConjI
import Definitions.hex_83.hex_ba.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LeadMinorK
import Definitions.hex_ca.hex_6b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_FramesPt
import Theorems.hex_65.hex_86.Thm_Formalism_MainNotions_S_Pv_Frames_tT_mem_UH
import Theorems.hex_37.hex_69.Thm_Formalism_MainNotions_S_Pv_Frames_tT_mul_tTi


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
theorem _root_.solution {k r : ℕ} : Hpk k r * tTi k r = (tT k r)ᴴ * Hpk k r := by
  have h : (tT k r)ᴴ * Hpk k r * tT k r = Hpk k r := tT_mem_UH k r
  calc Hpk k r * tTi k r = (tT k r)ᴴ * Hpk k r * tT k r * tTi k r := by rw [h]
    _ = (tT k r)ᴴ * Hpk k r := by rw [Matrix.mul_assoc _ (tT k r), tT_mul_tTi, Matrix.mul_one]
end Formalism.MainNotions.S.Pv.Frames
