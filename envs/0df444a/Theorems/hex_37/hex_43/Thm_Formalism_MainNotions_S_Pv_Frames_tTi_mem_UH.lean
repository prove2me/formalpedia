-- Prove2me | Theorems.hex_37.hex_43.Thm_Formalism_MainNotions_S_Pv_Frames_tTi_mem_UH
-- name    : Formalism.MainNotions.S.Pv.Frames.tTi_mem_UH
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T20:39:37.918154+00:00
-- url     : https://prove2.me/theorems/374300b1-fbb1-5977-840d-68eaf3968a23
-- title:
--   Frames: t Ti mem UH
-- statement:
--   The Frames construction uses the t Ti mem UH property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/FrobeniusCoefficientMemLp/FramesTor.lean#L116-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/FrobeniusCoefficientMemLp/FramesTor.lean#L116-L119

import Definitions.hex_2e.hex_ed.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RootMeasBig
import Definitions.hex_24.hex_52.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_FramesTor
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

theorem Formalism.MainNotions.S.Pv.Frames.tTi_mem_UH (k r : ℕ) : tTi k r ∈ UH (Hpk k r) := by sorry
