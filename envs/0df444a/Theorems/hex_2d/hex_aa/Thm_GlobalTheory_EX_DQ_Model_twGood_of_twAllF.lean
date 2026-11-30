-- Prove2me | Theorems.hex_2d.hex_aa.Thm_GlobalTheory_EX_DQ_Model_twGood_of_twAllF
-- name    : GlobalTheory.EX.DQ.Model.twGood_of_twAllF
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T07:26:57.45414+00:00
-- url     : https://prove2.me/theorems/2daa8e5a-abdf-54bc-9e00-7486600cd15e
-- title:
--   Model: tw Good of tw All F
-- statement:
--   The Model construction uses the tw Good of tw All F property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GlobalTwisting/NotMtStableOfFree.lean#L185-L189
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GlobalTwisting/NotMtStableOfFree.lean#L185-L189

import Mathlib
import Definitions.hex_30.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_FamilyClassSevenDutiesAndStableLattices
import Definitions.hex_be.hex_9d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdmissibleIndexBoundAllPowers
import Definitions.hex_f3.hex_49.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_NotMtStableOfFree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.EX GlobalTheory.EX.DQ GlobalTheory.EX.DQ.Model
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.GlobalTheoryTheory GlobalTheory.EX GlobalTheory.EX.OB NumberField

theorem GlobalTheory.EX.DQ.Model.twGood_of_twAllF {eps : ℝ} {Fm : FamP eps} (h : TwAllF Fm) : TwGood Fm := by sorry
