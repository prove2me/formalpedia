-- Prove2me | Theorems.hex_06.hex_f7.Thm_GlobalTheory_Fc_FourBoundsAtBundles_p_div_of_div3g
-- name    : GlobalTheory.Fc.FourBoundsAtBundles.p_div_of_div3g
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T03:46:47.668488+00:00
-- url     : https://prove2.me/theorems/06f76171-07c8-5e59-a95d-e5525ee9ab05
-- title:
--   Four Bounds At Bundles: p div of div3g
-- statement:
--   The Four Bounds At Bundles construction uses the p div of div3g property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/ThirdPlaceSeries/TupAllUsedPart.lean#L24-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/ThirdPlaceSeries/TupAllUsedPart.lean#L24-L26

import Definitions.hex_2d.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RowOfCovolumeOntoGrid
import Definitions.hex_68.hex_78.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_CohomologicalCsdTempered
import Definitions.hex_03.hex_bf.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_SummandFunctionalBound
import Definitions.hex_b0.hex_bf.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_PtOf
import Definitions.hex_53.hex_90.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_TupAllUsedPart
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
open Formalism.BasicNotions Formalism.MainNotions GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem.Top GlobalTheory.Fc
open GlobalTheory GlobalTheory.Fc GlobalTheory.Fc.FourBoundsAtBundles

theorem GlobalTheory.Fc.FourBoundsAtBundles.p_div_of_div3g {D : D7} {O : Obj D} {c : ℝ} (b : _root_.GlobalTheory.Fc.Ind.PointSummands D O c) (h : GlobalTheory.Cp.DivRows3G b.P) : _root_.GlobalTheory.Fc.Ind.DivisorPointSummands D O c b := by sorry
