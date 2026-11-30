-- Prove2me | Theorems.hex_2f.hex_46.Thm_Formalism_MainNotions_S_Pv_Frames_ptEntry_tB
-- name    : Formalism.MainNotions.S.Pv.Frames.ptEntry_tB
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T20:47:47.631029+00:00
-- url     : https://prove2.me/theorems/2f4666d9-a680-4e3a-9fb8-bda2402c35af
-- title:
--   Frames: pt Entry t B
-- statement:
--   The Frames construction uses the pt Entry t B property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/FrobeniusCoefficientMemLp/FramesPt.lean#L14-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/FrobeniusCoefficientMemLp/FramesPt.lean#L14-L26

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

theorem Formalism.MainNotions.S.Pv.Frames.ptEntry_tB (r : ℕ) : ∀ (bs : List (ℂ × ℕ)) (o i j : ℕ),
    ptEntry (tB r o bs) i j = (-1 : ℂ) ^ r * (-Complex.I) ^ (2 * o + i + j) * ptEntry bs i j
  := by sorry
