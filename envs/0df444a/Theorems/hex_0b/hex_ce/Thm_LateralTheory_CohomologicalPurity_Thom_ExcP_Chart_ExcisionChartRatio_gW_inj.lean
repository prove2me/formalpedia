-- Prove2me | Theorems.hex_0b.hex_ce.Thm_LateralTheory_CohomologicalPurity_Thom_ExcP_Chart_ExcisionChartRatio_gW_inj
-- name    : LateralTheory.CohomologicalPurity.Thom.ExcP.Chart.ExcisionChartRatio.gW_inj
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T20:07:47.425259+00:00
-- url     : https://prove2.me/theorems/0bceafb9-4823-576f-b7b6-933b9886e62c
-- title:
--   Excision Chart Ratio: g W inj
-- statement:
--   The Excision Chart Ratio construction uses the g W inj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/WeightedVectorLaurentEvalHomTOne.lean#L261-L284
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/WeightedVectorLaurentEvalHomTOne.lean#L261-L284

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

theorem LateralTheory.CohomologicalPurity.Thom.ExcP.Chart.ExcisionChartRatio.gW_inj (n : ℕ) (U : Scheme.{0}ᵒᵖ) (x x' : ((W d R).obj (op (SimplexCategory.mk n))).obj U)
    (h : ∀ i, (gW d R).app U (((W d R).map (vtx n i).op).app U x) =
      (gW d R).app U (((W d R).map (vtx n i).op).app U x')) : x = x' := by sorry
