-- Prove2me | solution 1 for Formalism.MainNotions.S.Pv.Frames.UW_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T16:40:33.457395+00:00
-- url     : https://prove2.me/submissions/aefe0cca-c581-41f5-ad75-0ed501615f0f

import Definitions.hex_24.hex_52.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_FramesTor
import Definitions.hex_5f.hex_a0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_BigCellConjI
import Theorems.hex_d1.hex_a7.Thm_Formalism_MainNotions_S_Pv_Frames_UW_dT
import Theorems.hex_8e.hex_d2.Thm_Formalism_MainNotions_S_Pv_Frames_conj_eq_self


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
theorem _root_.solution {k r : ℕ} {z : Fin (2 * r + k + 1) → ℂ} {h : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ}
    (hh : h ∈ UWset k r z) : tT k r * h * tTi k r = h := conj_eq_self (UW_dT hh)
end Formalism.MainNotions.S.Pv.Frames
