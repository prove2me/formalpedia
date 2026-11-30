-- Prove2me | Theorems.hex_2c.hex_66.Thm_GlobalTheory_JumpSets_hc_low_pos
-- name    : GlobalTheory.JumpSets.hc_low_pos
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T00:14:03.438712+00:00
-- url     : https://prove2.me/theorems/2c66b008-a624-595d-aab4-e30fd4e97b8c
-- title:
--   Jump Sets: hc low pos
-- statement:
--   The Jump Sets construction uses the hc low pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/JumpSetDistinctOfRealPlaceFacts.lean#L95-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/JumpSetDistinctOfRealPlaceFacts.lean#L95-L98

import Mathlib
import Definitions.hex_c6.hex_e2.Def_Formalism_SharpRestriction_LevelLetterCocycles_AdmissibleParameterJ
import Definitions.hex_8e.hex_73.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsInertiaCharpolyFactorOfTameType
import Definitions.hex_cb.hex_61.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_JumpSetDistinctOfRealPlaceFacts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.JumpSets
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.AdmissibleParameterJ
variable {D : D7}
variable {R : Ranks} (P : HCParam R)

theorem GlobalTheory.JumpSets.hc_low_pos (jj : Fin R.m) (i : Fin R.m) (h : i.1 ≤ jj.1) : ((R.t : ℚ) + 3) / 2 ≤ P.e jj - P.b i := by sorry
