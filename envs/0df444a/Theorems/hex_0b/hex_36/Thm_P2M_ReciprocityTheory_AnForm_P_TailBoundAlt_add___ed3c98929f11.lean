-- Prove2me | Theorems.hex_0b.hex_36.Thm_P2M_ReciprocityTheory_AnForm_P_TailBoundAlt_add___ed3c98929f11
-- name    : P2M_ReciprocityTheory_AnForm_P_TailBoundAlt_add___ed3c98929f11
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T08:32:56.874138+00:00
-- url     : https://prove2.me/theorems/0b36d8f0-4f25-5db5-9da1-e5478d02eae5
-- title:
--   P2 M Reciprocity Theory An Form P Tail Bound Alt add   ed3c98929f11: P2 M Reciprocity Theory An Form P Tail Bound Alt add   ed3c98929f11
-- statement:
--   The P2 M Reciprocity Theory An Form P Tail Bound Alt add   ed3c98929f11 construction uses the P2 M Reciprocity Theory An Form P Tail Bound Alt add   ed3c98929f11 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/LeviForms/TailBoundA.lean#L280-L281
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/LeviForms/TailBoundA.lean#L280-L281

import Definitions.hex_3c.hex_fa.Def_ReciprocityTheory_AnalyticForms_LeviForms_TailCut
import Definitions.hex_f9.hex_78.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PLLocalStatement
import Definitions.hex_61.hex_6a.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Stokes
import Definitions.hex_d3.hex_c6.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PotentialContDiffAt
import Definitions.hex_c1.hex_8d.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_SNCAtlas
import Definitions.hex_2e.hex_fd.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_IntegrableOnTargetOfTsupport
import Definitions.hex_7d.hex_bb.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_DegreeInhab
import Definitions.hex_52.hex_50.Def_ReciprocityTheory_AnalyticForms_LeviForms_PullDominateStatement
import Definitions.hex_56.hex_8e.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftB
import Definitions.hex_1c.hex_8d.Def_ReciprocityTheory_AnalyticForms_LeviForms_TailBoundA
import Theorems.hex_95.hex_f2.Thm_P2M_ReciprocityTheory_AnForm_M_add___822b92b3e7e3

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.P
open Filter Topology MeasureTheory ReciprocityTheory.AnForm.M FinHolAtlas
open scoped ContDiff
noncomputable section
open ReciprocityTheory.AnForm.P.TailBoundAlt

theorem P2M_ReciprocityTheory_AnForm_P_TailBoundAlt_add___ed3c98929f11 {X : Type} [TopologicalSpace X] (P Q : LocPot X) :
    (P + Q).φ = fun x y => P.φ x y + Q.φ x y := by sorry

alias «ReciprocityTheory».«AnForm».«P».«TailBoundAlt».«add_φ» := P2M_ReciprocityTheory_AnForm_P_TailBoundAlt_add___ed3c98929f11
