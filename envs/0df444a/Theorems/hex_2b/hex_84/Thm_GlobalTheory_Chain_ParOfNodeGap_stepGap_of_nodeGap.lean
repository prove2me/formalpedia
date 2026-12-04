-- Prove2me | Theorems.hex_2b.hex_84.Thm_GlobalTheory_Chain_ParOfNodeGap_stepGap_of_nodeGap
-- name    : GlobalTheory.Chain.ParOfNodeGap.stepGap_of_nodeGap
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T00:02:27.470954+00:00
-- url     : https://prove2.me/theorems/2b846dff-5db7-52ed-9c25-641944fd648e
-- title:
--   Par Of Node Gap: step Gap of node Gap
-- statement:
--   The Par Of Node Gap construction uses the step Gap of node Gap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ChainParOfNodeGap.lean#L80-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ChainParOfNodeGap.lean#L80-L108

import Mathlib
import Definitions.hex_85.hex_4c.Def_Formalism_LocalRingCardinality_HeightBoundGeFourthPowerRank
import Definitions.hex_b6.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsStepWeil
import Definitions.hex_b1.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HermitianParamOppositeSignEntriesDistGeGap
import Definitions.hex_13.hex_88.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ChainParIffStepGap
import Definitions.hex_a8.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ChainParOfNodeGap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.IndefR.Links Formalism.IndefR.Mult
open GlobalTheory.IndefiniteRowSideFullHecke.WeilSignShift (NcGapGt NcGapGe minSig lamS lamT StepGap)
open GlobalTheory.Chain.ItPairCompare GlobalTheory.Chain.ParOfSizes
open GlobalTheory GlobalTheory.Chain GlobalTheory.Chain.ParOfNodeGap

theorem GlobalTheory.Chain.ParOfNodeGap.stepGap_of_nodeGap {D : D7} (h : D.NodeGap (4 * ((D.R.N D.R.m : ℕ) : ℝ) ^ 3 + 2 * D.R.t + 6))
    (k : Fin D.R.m) : StepGap D k := by sorry
