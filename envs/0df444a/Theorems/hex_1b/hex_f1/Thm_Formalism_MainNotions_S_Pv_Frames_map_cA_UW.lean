-- Prove2me | Theorems.hex_1b.hex_f1.Thm_Formalism_MainNotions_S_Pv_Frames_map_cA_UW
-- name    : Formalism.MainNotions.S.Pv.Frames.map_cA_UW
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T21:08:08.838866+00:00
-- url     : https://prove2.me/theorems/1bf13505-4d30-59fa-99a8-12ebcdfc5921
-- title:
--   Frames: map c A UW
-- statement:
--   The Frames construction uses the map c A UW property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/FrobeniusCoefficientMemLp/FramesMeas.lean#L331-L343
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/FrobeniusCoefficientMemLp/FramesMeas.lean#L331-L343

import Definitions.hex_5f.hex_a0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_BigCellConjI
import Definitions.hex_ee.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SpanMemOfImage
import Definitions.hex_fc.hex_18.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_FramesMeas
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

theorem Formalism.MainNotions.S.Pv.Frames.map_cA_UW {z : Fin (2 * r + k + 1) → ℂ} {μ : Measure (Mt k r)} (h : IsHaarOn (UWset k r z) μ) :
    μ.map (cA k r) = μ := by sorry
