-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P5.HerB.fderiv_chin_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T13:43:09.995483+00:00
-- url     : https://prove2.me/submissions/22b7d247-4515-4cd3-9219-371c51589853

import Definitions.hex_ab.hex_25.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TendstoIntUv
import Definitions.hex_20.hex_fd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExistsFderivChiBound
import Theorems.hex_ae.hex_6c.Thm_Formalism_FourierDecayAlt_P5_HerB_chin_eventually_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
open scoped ComplexConjugate InnerProductSpace ContDiff
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P5.HerB
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P5.HerA
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace Formalism.FourierDecayAlt.P5.HerB
theorem _root_.solution (n : ℕ) (w : ℂ) (hw : ‖w‖ < (n : ℝ) + 1) : fderiv ℝ (chin n) w = 0 := by
  rw [(chin_eventually_one n w hw).fderiv_eq]
  exact fderiv_const_apply _
end Formalism.FourierDecayAlt.P5.HerB
