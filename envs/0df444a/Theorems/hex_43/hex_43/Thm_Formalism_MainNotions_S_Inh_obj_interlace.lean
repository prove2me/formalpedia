-- Prove2me | Theorems.hex_43.hex_43.Thm_Formalism_MainNotions_S_Inh_obj_interlace
-- name    : Formalism.MainNotions.S.Inh.obj_interlace
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T07:16:28.701218+00:00
-- url     : https://prove2.me/theorems/4343867d-eeb8-4fb6-8137-a05ff1a1baa5
-- title:
--   Inh: obj interlace
-- statement:
--   The Inh construction uses the obj interlace property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/NonemptyParameterModels/NumericSettingWithGapSatisfiable.lean#L273-L291
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/NonemptyParameterModels/NumericSettingWithGapSatisfiable.lean#L273-L291

import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_db.hex_db.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_GBasic
import Definitions.hex_5e.hex_3c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleySignature
import Definitions.hex_91.hex_56.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_NumericSettingWithGapSatisfiable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Inh
open Matrix Formalism.QuantumDeterminants Formalism.QuantumDeterminants.GBasic
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

theorem Formalism.MainNotions.S.Inh.obj_interlace (R : Formalism.BasicNotions.Ranks) (P : Formalism.BasicNotions.HCParam R) :
    InterlaceS (by omega : R.k ≤ 2 * R.rS + R.k + 1) (fun i => ((P.u i : ℚ) : ℝ)) (lamSH R P) := by sorry
