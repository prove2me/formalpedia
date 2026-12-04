-- Prove2me | Theorems.hex_3b.hex_b1.Thm_GlobalTheory_ConstTermSmooth_continuousOn_chart
-- name    : GlobalTheory.ConstTermSmooth.continuousOn_chart
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T09:02:50.053215+00:00
-- url     : https://prove2.me/theorems/3bb160de-f880-5aa2-9eef-55794124306b
-- title:
--   Const Term Smooth: continuous On chart
-- statement:
--   The Const Term Smooth construction uses the continuous On chart property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConstantTermAutomorphicFormIntegral.lean#L43-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConstantTermAutomorphicFormIntegral.lean#L43-L56

import Mathlib
import Definitions.hex_c4.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CentralNilGL
import Definitions.hex_19.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlkEquivInl
import Definitions.hex_0f.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_T2SpaceAdelicGeneralLinearGroupNumberField
import Definitions.hex_5d.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermAutomorphicFormIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory GlobalTheory.CuspRep Topology
open scoped ContDiff
open GlobalTheory GlobalTheory.ConstTermSmooth
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}

theorem GlobalTheory.ConstTermSmooth.continuousOn_chart {φ : GA E a → ℂ} (hφ : Continuous φ) :
    ContinuousOn (fun p : GA E a × Lie E a => chart φ p.1 p.2) (Set.univ ×ˢ invSet E a) := by sorry
