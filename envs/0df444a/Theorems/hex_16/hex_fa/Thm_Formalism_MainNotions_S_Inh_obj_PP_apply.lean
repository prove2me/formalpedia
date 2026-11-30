-- Prove2me | Theorems.hex_16.hex_fa.Thm_Formalism_MainNotions_S_Inh_obj_PP_apply
-- name    : Formalism.MainNotions.S.Inh.obj_PP_apply
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T20:37:36.763233+00:00
-- url     : https://prove2.me/theorems/16fabbc6-1f04-5a59-837f-807bc2a3dd4d
-- title:
--   Inh: obj PP apply
-- statement:
--   The Inh construction uses the obj PP apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/NonemptyParameterModels/NumericSettingWithGapSatisfiable.lean#L69-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/NonemptyParameterModels/NumericSettingWithGapSatisfiable.lean#L69-L96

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

theorem Formalism.MainNotions.S.Inh.obj_PP_apply (k r : ℕ) (i j : Fin (2 * r + k + 1)) :
    ((obj_PU k r)ᴴ * obj_PU k r) i j = (1 : Matrix _ _ ℂ) i j := by sorry
