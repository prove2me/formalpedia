-- Prove2me | Theorems.hex_1a.hex_50.Thm_LateralTheory_CohomologicalPurity_Thom_ExcP_Chart_wb_mono
-- name    : LateralTheory.CohomologicalPurity.Thom.ExcP.Chart.wb_mono
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:59:09.065073+00:00
-- url     : https://prove2.me/theorems/1a50540d-43d7-5f9d-a108-6153e39ec1ff
-- title:
--   Chart: wb mono
-- statement:
--   The Chart construction uses the wb mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafWCovPf.lean#L21-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafWCovPf.lean#L21-L23

import Definitions.hex_7a.hex_93.Def_Development_EtaleCohomology_CohomologicalPurity_LeafChartFactPf
import Definitions.hex_f4.hex_97.Def_Development_EtaleCohomology_CohomologicalPurity_LeafWCovPf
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
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Thom LateralTheory.CohomologicalPurity.Thom.ExcP LateralTheory.CohomologicalPurity.Thom.ExcP.Chart

theorem LateralTheory.CohomologicalPurity.Thom.ExcP.Chart.wb_mono (d : ℕ) (R : Type) [CommRing R] : Mono (wb d R) := by sorry
