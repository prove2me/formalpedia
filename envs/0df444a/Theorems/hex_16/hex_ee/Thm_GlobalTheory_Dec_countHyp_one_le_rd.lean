-- Prove2me | Theorems.hex_16.hex_ee.Thm_GlobalTheory_Dec_countHyp_one_le_rd
-- name    : GlobalTheory.Dec.countHyp_one_le_rd
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T22:52:12.717479+00:00
-- url     : https://prove2.me/theorems/16eec421-d230-4473-aa09-b250d3ef1ec4
-- title:
--   Dec: count Hyp one le rd
-- statement:
--   The Dec construction uses the count Hyp one le rd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CountHypPAtAddQAt.lean#L9-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CountHypPAtAddQAt.lean#L9-L14

import Mathlib
import Definitions.hex_ba.hex_eb.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_ConvolutionSmoothL2
import Definitions.hex_dd.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CountHypPAtAddQAt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec
open scoped InnerProductSpace ContDiff
open GlobalTheory GlobalTheory.Dec

theorem GlobalTheory.Dec.countHyp_one_le_rd (I : AutInst) : 1 ≤ I.rd := by sorry
