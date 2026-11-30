-- Prove2me | Theorems.hex_16.hex_2a.Thm_Formalism_MainNotions_S_Pv_Frames_eI_val
-- name    : Formalism.MainNotions.S.Pv.Frames.eI_val
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T07:08:50.296073+00:00
-- url     : https://prove2.me/theorems/162ad67a-a3bd-5ef6-bd03-5a1d39937925
-- title:
--   Frames: e I val
-- statement:
--   The Frames construction uses the e I val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/FrobeniusCoefficientMemLp/BigCellConjI.lean#L16-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/FrobeniusCoefficientMemLp/BigCellConjI.lean#L16-L16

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

theorem Formalism.MainNotions.S.Pv.Frames.eI_val {k r : ℕ} (a : Fin r) : (eI k r a).val = a.val := by sorry
