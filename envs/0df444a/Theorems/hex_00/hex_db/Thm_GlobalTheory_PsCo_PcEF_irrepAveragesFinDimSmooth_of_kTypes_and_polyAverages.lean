-- Prove2me | Theorems.hex_00.hex_db.Thm_GlobalTheory_PsCo_PcEF_irrepAveragesFinDimSmooth_of_kTypes_and_polyAverages
-- name    : GlobalTheory.PsCo.PcEF.irrepAveragesFinDimSmooth_of_kTypes_and_polyAverages
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T07:03:33.801584+00:00
-- url     : https://prove2.me/theorems/00dba04f-8097-5bb1-8a7e-688e5a83afc1
-- title:
--   Pc EF: irrep Averages Fin Dim Smooth of k Types and poly Averages
-- statement:
--   The Pc EF construction uses the irrep Averages Fin Dim Smooth of k Types and poly Averages property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IrrepAveragesFinDimSmoothOfKTypesAndPolyAverages.lean#L50-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IrrepAveragesFinDimSmoothOfKTypesAndPolyAverages.lean#L50-L73

import Mathlib
import Definitions.hex_1d.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinDimStableIsSumOfKTypes
import Definitions.hex_a4.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolyAveragesFiniteWeightStableSubspace
import Definitions.hex_63.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DatumEquiv
import Definitions.hex_2c.hex_5e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_VdmSplit
import Definitions.hex_4a.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAdmissibleSubTop
import Definitions.hex_1e.hex_60.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AnalyticIntertwiners_SubquotientNontrivial
import Definitions.hex_08.hex_99.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_MeasurePreservingMulRight
import Definitions.hex_db.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IrrepAveragesFinDimSmoothOfKTypesAndPolyAverages
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory ReciprocityTheory.ChartRestriction.DS
open GlobalTheory GlobalTheory.PsCo GlobalTheory.PsCo.PcEF
open GlobalTheory.PsCo.PcEG
variable {n : ℕ}

theorem GlobalTheory.PsCo.PcEF.irrepAveragesFinDimSmooth_of_kTypes_and_polyAverages : SumTypes → PolyAvg → RangeFD := by sorry
