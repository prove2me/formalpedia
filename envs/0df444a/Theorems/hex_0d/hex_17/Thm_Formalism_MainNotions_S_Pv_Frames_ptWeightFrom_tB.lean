-- Prove2me | Theorems.hex_0d.hex_17.Thm_Formalism_MainNotions_S_Pv_Frames_ptWeightFrom_tB
-- name    : Formalism.MainNotions.S.Pv.Frames.ptWeightFrom_tB
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T20:43:39.675462+00:00
-- url     : https://prove2.me/theorems/0d1770ee-1eb8-5e7f-9cc1-9167476ea238
-- title:
--   Frames: pt Weight From t B
-- statement:
--   The Frames construction uses the pt Weight From t B property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/FrobeniusCoefficientMemLp/FramesPt.lean#L70-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/FrobeniusCoefficientMemLp/FramesPt.lean#L70-L83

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

theorem Formalism.MainNotions.S.Pv.Frames.ptWeightFrom_tB (k r : ℕ) (T T' : ℝ) : ∀ (bs : List (ℂ × ℕ)) (o a : ℕ),
    ptWeightFrom k r T T' a (tB r o bs) = ptWeightFrom k r T T' a bs
  := by sorry
