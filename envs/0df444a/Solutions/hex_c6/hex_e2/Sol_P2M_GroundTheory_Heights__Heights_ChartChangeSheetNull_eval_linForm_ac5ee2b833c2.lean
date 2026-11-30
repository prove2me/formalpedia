-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_ChartChangeSheetNull_eval_linForm_ac5ee2b833c2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T11:06:07.050252+00:00
-- url     : https://prove2.me/submissions/64d59daa-af50-41bb-b0b4-a8b9a1987c96

import Mathlib
import Definitions.hex_4d.hex_33.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StChartChangeSheetNull
import Definitions.hex_14.hex_17.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSheetOnlyNull
import Definitions.hex_fb.hex_64.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PDiscriminantSheetCover
import Definitions.hex_f2.hex_08.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PBadSetSmaller
import Definitions.hex_dc.hex_4a.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PChartChangeSheetNull

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial MeasureTheory Filter Topology Matrix ComplexSets
noncomputable section
open GroundTheory.Heights₂.Heights.ChartChangeSheetNull
variable {n d : ℕ}
namespace GroundTheory.Heights₂.Heights.ChartChangeSheetNull
theorem _root_.solution (u x : Fin n → ℂ) : eval x (linForm u) = linEval u x := by
  simp [linForm, linEval]
end GroundTheory.Heights₂.Heights.ChartChangeSheetNull
