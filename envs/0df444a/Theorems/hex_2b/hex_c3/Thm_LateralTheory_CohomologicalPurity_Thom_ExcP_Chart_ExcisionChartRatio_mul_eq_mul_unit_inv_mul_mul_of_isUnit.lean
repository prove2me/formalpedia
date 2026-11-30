-- Prove2me | Theorems.hex_2b.hex_c3.Thm_LateralTheory_CohomologicalPurity_Thom_ExcP_Chart_ExcisionChartRatio_mul_eq_mul_unit_inv_mul_mul_of_isUnit
-- name    : LateralTheory.CohomologicalPurity.Thom.ExcP.Chart.ExcisionChartRatio.mul_eq_mul_unit_inv_mul_mul_of_isUnit
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T20:07:53.953477+00:00
-- url     : https://prove2.me/theorems/2bc3695d-d332-5f47-a2a2-d0f7a5d9abdc
-- title:
--   Excision Chart Ratio: mul eq mul unit inv mul mul of is Unit
-- statement:
--   The Excision Chart Ratio construction uses the mul eq mul unit inv mul mul of is Unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/WeightedVectorLaurentEvalHomTOne.lean#L286-L287
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/WeightedVectorLaurentEvalHomTOne.lean#L286-L287

import Definitions.hex_56.hex_53.Def_Development_EtaleCohomology_CohomologicalPurity_LeafWCechRec
import Definitions.hex_c3.hex_bf.Def_Development_EtaleCohomology_CohomologicalPurity_WeightedVectorLaurentEvalHomTOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Thom LateralTheory.CohomologicalPurity.Thom.ExcP LateralTheory.CohomologicalPurity.Thom.ExcP.Chart LateralTheory.CohomologicalPurity.Thom.ExcP.Chart.ExcisionChartRatio
variable {d : ℕ}
variable {R : Type} [CommRing R]

theorem LateralTheory.CohomologicalPurity.Thom.ExcP.Chart.ExcisionChartRatio.mul_eq_mul_unit_inv_mul_mul_of_isUnit {S : Type} [CommRing S] (p q c : S) (hq : IsUnit q) : p * c = p * ↑hq.unit⁻¹ * (q * c) := by sorry
