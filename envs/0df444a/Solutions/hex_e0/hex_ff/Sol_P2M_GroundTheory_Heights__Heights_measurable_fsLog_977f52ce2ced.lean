-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_measurable_fsLog_977f52ce2ced
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:13:00.391695+00:00
-- url     : https://prove2.me/submissions/6318e85f-2dda-41b6-b5fc-9bb2063d6dfa

import Mathlib
import Definitions.hex_e5.hex_95.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_StatementsConeChartArea
import Definitions.hex_06.hex_3d.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_StatementsConeChartIntegrable
import Definitions.hex_75.hex_a6.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PFsLogSmul
import Definitions.hex_60.hex_e3.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PConeIntegralChart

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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial MeasureTheory Matrix Filter Topology
open ReciprocityTheory.ChartRestriction.G.Geo (MRing PBlk IsSheet sheetDensity ptsIntegralAt pot)
namespace GroundTheory.Heights₂.Heights
theorem _root_.solution {n : ℕ} (h : HermNorm n) (u : Fin n → ℂ) : Measurable (fsLog h u) := by
  unfold fsLog HermNorm.dualNorm
  simp only [Matrix.mulVec, dotProduct]
  exact Real.measurable_log.comp (Measurable.div (Continuous.measurable (by fun_prop))
    (Continuous.measurable (by fun_prop)))
end GroundTheory.Heights₂.Heights
