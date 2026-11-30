-- Prove2me | Theorems.hex_0c.hex_2b.Thm_Formalism_MainNotions_S_Inh_lambda_numeric_setting_eq
-- name    : Formalism.MainNotions.S.Inh.lambda_numeric_setting_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T20:37:34.121968+00:00
-- url     : https://prove2.me/theorems/0c2b1b87-3994-5918-a8fb-be93245243d3
-- title:
--   Inh: lambda numeric setting eq
-- statement:
--   The Inh construction uses the lambda numeric setting eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/NonemptyParameterModels/NumericSettingWithGapSatisfiable.lean#L314-L318
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/NonemptyParameterModels/NumericSettingWithGapSatisfiable.lean#L314-L318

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

theorem Formalism.MainNotions.S.Inh.lambda_numeric_setting_eq (k r : ℕ) (C : ℝ) (i : Fin (2 * r + k + 1)) :
    Formalism.MainNotions.CayleySignature.lam48 k r (integerHighParameter k) (evenlySpacedLowParameter k r C) i =
      if i.val < k - 1 then (k : ℝ) - (i.val : ℝ) else -(((i.val - (k - 1) : ℕ) : ℝ) * (gapScaleForNumericSetting k r C : ℝ)) := by sorry
