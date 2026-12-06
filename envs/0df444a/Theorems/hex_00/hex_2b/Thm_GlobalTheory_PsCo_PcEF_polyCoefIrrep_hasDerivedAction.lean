-- Prove2me | Theorems.hex_00.hex_2b.Thm_GlobalTheory_PsCo_PcEF_polyCoefIrrep_hasDerivedAction
-- name    : GlobalTheory.PsCo.PcEF.polyCoefIrrep_hasDerivedAction
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T06:46:48.508874+00:00
-- url     : https://prove2.me/theorems/002bacc6-f441-51b0-8c2a-4afe6ef5ae0b
-- title:
--   Pc EF: poly Coef Irrep has Derived Action
-- statement:
--   The Pc EF construction uses the poly Coef Irrep has Derived Action property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolyCoefIrrepHasDerivedAction.lean#L193-L218
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolyCoefIrrepHasDerivedAction.lean#L193-L218

import Definitions.hex_63.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DatumEquiv
import Definitions.hex_2c.hex_5e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_VdmSplit
import Definitions.hex_2f.hex_69.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_ContinuousRepresentations_URepCompRed
import Definitions.hex_d3.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolyCoefIrrepHasDerivedAction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PsCo.PcEG
noncomputable section
open Matrix
open GlobalTheory GlobalTheory.PsCo GlobalTheory.PsCo.PcEF
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.S7 ReciprocityTheory.ChartRestriction.DS.HW

theorem GlobalTheory.PsCo.PcEF.polyCoefIrrep_hasDerivedAction : ToKType := by sorry
