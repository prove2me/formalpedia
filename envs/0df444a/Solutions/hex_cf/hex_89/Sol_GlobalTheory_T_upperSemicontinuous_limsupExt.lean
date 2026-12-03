-- Prove2me | solution 1 for GlobalTheory.T.upperSemicontinuous_limsupExt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T08:08:43.499714+00:00
-- url     : https://prove2.me/submissions/ae05fc0b-002f-4c14-a582-b820a0f8e038

import Mathlib
import Definitions.hex_ac.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UpperSemicontinuousLimsupExt
import Mathlib
import Definitions.hex_91.hex_ca.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_QuasiPlurisubharmonic
import Definitions.hex_9e.hex_60.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshExt
import Definitions.hex_05.hex_53.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshMoll
import Definitions.hex_92.hex_cc.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshBasic
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_73.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UpperSemicontinuousLimsupExtStatement
import Theorems.hex_b0.hex_9d.Thm_GlobalTheory_limsupExt_usc_all


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (Y : Type) [TopologicalSpace Y] (S : Set Y) (u : Y → ℝ), UpperSemicontinuous (GlobalTheory.IndefiniteRowSideFullHecke.QuasiPlurisubharmonic.limsupExt S u) := by
  first | exact @GlobalTheory.limsupExt_usc_all | exact GlobalTheory.limsupExt_usc_all | (intros; apply GlobalTheory.limsupExt_usc_all <;> assumption)
end _root_.GlobalTheory.T
