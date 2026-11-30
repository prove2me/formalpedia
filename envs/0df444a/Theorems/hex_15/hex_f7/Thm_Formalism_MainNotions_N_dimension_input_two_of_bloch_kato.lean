-- Prove2me | Theorems.hex_15.hex_f7.Thm_Formalism_MainNotions_N_dimension_input_two_of_bloch_kato
-- name    : Formalism.MainNotions.N.dimension_input_two_of_bloch_kato
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T20:33:10.775465+00:00
-- url     : https://prove2.me/theorems/15f74f3f-35c2-544b-8cc3-779ec210d394
-- title:
--   N: dimension input two of bloch kato
-- statement:
--   The N construction uses the dimension input two of bloch kato property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/JointConditionsZpowers/DimensionInputTwoOfBlochKato.lean#L14-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/JointConditionsZpowers/DimensionInputTwoOfBlochKato.lean#L14-L16

import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_eb.hex_bc.Def_Formalism_SharpRestriction_LevelLetterCocycles_BlochKatoDuality
import Definitions.hex_ab.hex_c9.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_DimensionInputTwoOfBlochKato
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N
open Formalism.BasicNotions

theorem Formalism.MainNotions.N.dimension_input_two_of_bloch_kato (D : D7) (h : Formalism.MainNotions.LocalSituation.Conclusion5 D) : Formalism.MainNotions.BlochKatoDuality.adm2 D := by sorry
