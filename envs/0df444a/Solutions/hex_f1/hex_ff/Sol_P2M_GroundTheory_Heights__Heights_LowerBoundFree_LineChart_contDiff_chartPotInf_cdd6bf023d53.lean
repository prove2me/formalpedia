-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_LineChart_contDiff_chartPotInf_cdd6bf023d53
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T14:12:53.7493+00:00
-- url     : https://prove2.me/submissions/08f62b2a-2d32-4ed2-8ce9-28615bc5e1b7

import Mathlib
import Definitions.hex_22.hex_3f.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_ProjLineChart
import Definitions.hex_2b.hex_2c.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsLaplacianLogGrowth
import Definitions.hex_dd.hex_65.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_ProjLineLaplace
import Theorems.hex_fc.hex_b1.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_LineChart_contDiff_log_h_068203dcfe61
import Theorems.hex_b6.hex_35.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_LineChart_contDiff_cons_last_f6d473989c27
import Theorems.hex_ea.hex_a7.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_LineChart_contDiff_lineLift_comp_a9707cde141c
import Theorems.hex_48.hex_90.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_LineChart_lineLift_ne_d92e68e3609b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology InnerProductSpace Laplacian MeasureTheory
open GroundTheory.Heights₂.Heights.LowerBoundFree.LineChart
namespace GroundTheory.Heights₂.Heights.LowerBoundFree.LineChart
theorem _root_.solution {A : HermLine (PBlk 2)} (hA : IsSmoothHerm A)
    (L : (Fin (1 + 1) → ℂ) ≃ₗ[ℂ] (((k : Unit) → PBlk 2 k) → ℂ)) : ContDiff ℝ 2 (chartPotInf A L) :=
  contDiff_log_h hA (contDiff_lineLift_comp L contDiff_cons_last)
    fun _ => lineLift_ne fun h => one_ne_zero (congrFun h 1)
end GroundTheory.Heights₂.Heights.LowerBoundFree.LineChart
