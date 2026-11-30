-- Prove2me | Theorems.hex_45.hex_92.Thm_Formalism_MainNotions_S_Pv_Frames_bigCell_conjI
-- name    : Formalism.MainNotions.S.Pv.Frames.bigCell_conjI
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T07:08:48.622588+00:00
-- url     : https://prove2.me/theorems/4592668e-71f3-506f-8989-f0e8a92132cc
-- title:
--   Frames: big Cell conj I
-- statement:
--   The Frames construction uses the big Cell conj I property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/FrobeniusCoefficientMemLp/BigCellConjI.lean#L139-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/FrobeniusCoefficientMemLp/BigCellConjI.lean#L139-L140

import Definitions.hex_24.hex_52.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_FramesTor
import Definitions.hex_5f.hex_a0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_BigCellConjI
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

theorem Formalism.MainNotions.S.Pv.Frames.bigCell_conjI {k r : ℕ} (c : Fin r → ℂ) (μ : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) :
    tTi k r * bigCell k r c μ * tT k r = bigCell k r c μ := by sorry
