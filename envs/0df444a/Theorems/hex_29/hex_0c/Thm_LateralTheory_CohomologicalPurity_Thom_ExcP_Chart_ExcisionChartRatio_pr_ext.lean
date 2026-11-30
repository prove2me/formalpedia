-- Prove2me | Theorems.hex_29.hex_0c.Thm_LateralTheory_CohomologicalPurity_Thom_ExcP_Chart_ExcisionChartRatio_pr_ext
-- name    : LateralTheory.CohomologicalPurity.Thom.ExcP.Chart.ExcisionChartRatio.pr_ext
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T20:07:47.371103+00:00
-- url     : https://prove2.me/theorems/290ca9ab-ae69-55c0-8c45-ea49dd7ac2d3
-- title:
--   Excision Chart Ratio: pr ext
-- statement:
--   The Excision Chart Ratio construction uses the pr ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/WeightedVectorLaurentEvalHomTOne.lean#L70-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/WeightedVectorLaurentEvalHomTOne.lean#L70-L77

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

theorem LateralTheory.CohomologicalPurity.Thom.ExcP.Chart.ExcisionChartRatio.pr_ext {X Y : Spc} (n : SimplexCategoryᵒᵖ) (U : Scheme.{0}ᵒᵖ) (w w' : ((X ⨯ Y).obj n).obj U)
    (h1 : ((prod.fst : X ⨯ Y ⟶ X).app n).app U w = ((prod.fst : X ⨯ Y ⟶ X).app n).app U w')
    (h2 : ((prod.snd : X ⨯ Y ⟶ Y).app n).app U w = ((prod.snd : X ⨯ Y ⟶ Y).app n).app U w') : w = w' := by sorry
