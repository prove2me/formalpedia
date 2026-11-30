-- Prove2me | Theorems.hex_15.hex_28.Thm_Formalism_MainNotions_S_Pv_Frames_phase_id
-- name    : Formalism.MainNotions.S.Pv.Frames.phase_id
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T20:43:32.516063+00:00
-- url     : https://prove2.me/theorems/15289247-b9ab-54b7-bc61-1d5ff958910c
-- title:
--   Frames: phase id
-- statement:
--   The Frames construction uses the phase id property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/FrobeniusCoefficientMemLp/FramesPt.lean#L154-L163
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/FrobeniusCoefficientMemLp/FramesPt.lean#L154-L163

import Definitions.hex_5f.hex_a0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_BigCellConjI
import Definitions.hex_83.hex_ba.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LeadMinorK
import Definitions.hex_ca.hex_6b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_FramesPt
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

theorem Formalism.MainNotions.S.Pv.Frames.phase_id (r a b : ℕ) (hb : b ≤ r) :
    Complex.I ^ b * star (Complex.I ^ a) * (-1 : ℂ) ^ (r - b) = (-1 : ℂ) ^ r * (-Complex.I) ^ (a + b) := by sorry
