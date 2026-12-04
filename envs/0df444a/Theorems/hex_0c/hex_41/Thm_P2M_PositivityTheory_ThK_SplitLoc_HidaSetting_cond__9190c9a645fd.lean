-- Prove2me | Theorems.hex_0c.hex_41.Thm_P2M_PositivityTheory_ThK_SplitLoc_HidaSetting_cond__9190c9a645fd
-- name    : P2M_PositivityTheory_ThK_SplitLoc_HidaSetting_cond__9190c9a645fd
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T03:11:57.978488+00:00
-- url     : https://prove2.me/theorems/0c4161f7-47fb-5ea1-9fc6-00c769595f00
-- title:
--   P2 M Positivity Theory Th K Split Loc Hida Setting cond  9190c9a645fd: P2 M Positivity Theory Th K Split Loc Hida Setting cond  9190c9a645fd
-- statement:
--   The P2 M Positivity Theory Th K Split Loc Hida Setting cond  9190c9a645fd construction uses the P2 M Positivity Theory Th K Split Loc Hida Setting cond  9190c9a645fd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CompactAveragingSplitting/EigenvectorLifting/ExistsUpperProjectionInverseTranspose.lean#L570-L572
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CompactAveragingSplitting/EigenvectorLifting/ExistsUpperProjectionInverseTranspose.lean#L570-L572

import Definitions.hex_e2.hex_42.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_SplitDict
import Definitions.hex_19.hex_d0.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_PairwiseDisjointCell
import Definitions.hex_22.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EventuallyDeepSubset
import Definitions.hex_8e.hex_84.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegrableZetaIntegrand
import Definitions.hex_70.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LocallyConstantExtensionByZero
import Definitions.hex_fb.hex_17.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_ExistsUpperProjectionInverseTranspose
import Theorems.hex_79.hex_2a.Thm_P2M_GlobalTheory_SplitFlip_IsRightTranslationIsometric_cond__7d1c9e0e004a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix Topology Filter
open scoped NNReal ENNReal Pointwise
noncomputable section
open PositivityTheory PositivityTheory.ThK PositivityTheory.ThK.SplitLoc
open GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.GLDoubling
open GlobalTheory.IwahoriInj (Deep)
attribute [-instance] Formalism.DoubleCosetMeasures.instMeasGL
attribute [local instance 10000] GlobalTheory.SplitWeil.matrixMeasurableSpace
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable [MeasurableSpace k] [BorelSpace k] {a a' : ℕ} {ϖ : kˣ} {α β ν : kˣ →* ℂˣ}
omit [MeasurableSpace k] [BorelSpace k]

theorem P2M_PositivityTheory_ThK_SplitLoc_HidaSetting_cond__9190c9a645fd (H : HidaSetting a a' ϖ α β ν) : ∃ e, CondLE ϖ e ν := by sorry

alias «PositivityTheory».«ThK».«SplitLoc».«HidaSetting».«condν» := P2M_PositivityTheory_ThK_SplitLoc_HidaSetting_cond__9190c9a645fd
