-- Prove2me | Theorems.hex_0d.hex_45.Thm_GlobalTheory_PZ_LTModel_cycK_ne_one
-- name    : GlobalTheory.PZ.LTModel.cycK_ne_one
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T09:43:19.9016+00:00
-- url     : https://prove2.me/theorems/0d45c4ad-50a6-5eb8-ad90-e41eca683cba
-- title:
--   LTModel: cyc K ne one
-- statement:
--   The LTModel construction uses the cyc K ne one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/LubinTateSeriesEqOfCoeffOneEq.lean#L290-L292
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/LubinTateSeriesEqOfCoeffOneEq.lean#L290-L292

import Mathlib
import Definitions.hex_95.hex_40.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LtSeries
import Definitions.hex_30.hex_31.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_MemEurOfTeichmullerSeries
import Definitions.hex_ca.hex_be.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LubinTateSeriesEqOfCoeffOneEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Filter Topology
open GlobalTheory GlobalTheory.PZ GlobalTheory.PZ.LTModel

theorem GlobalTheory.PZ.LTModel.cycK_ne_one : cycK ≠ 1 := by sorry
