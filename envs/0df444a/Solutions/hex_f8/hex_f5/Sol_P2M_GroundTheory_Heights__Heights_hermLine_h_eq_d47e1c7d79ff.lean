-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_hermLine_h_eq_d47e1c7d79ff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T11:52:34.325172+00:00
-- url     : https://prove2.me/submissions/caf1bee1-c830-4aad-a267-e308f371ff7a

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
theorem _root_.solution {n : ℕ} (S : Matrix (Fin n) (Fin n) ℂ) (hS : IsUnit S)
    (z : (Σ _ : Unit, PBlk n ()) → ℂ) :
    (IndefiniteRowSideFullHecke.ArithBezout.hermLine S hS).h z = ‖WithLp.toLp 2 (S *ᵥ fun i => z ⟨(), i⟩)‖ := by
  simp [IndefiniteRowSideFullHecke.ArithBezout.hermLine, ReciprocityTheory.ChartRestriction.G.Geo.HermLine.ofMetrics,
    IndefiniteRowSideFullHecke.ArithBezout.pointMetric]
end GroundTheory.Heights₂.Heights
