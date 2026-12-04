-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.RRMat.wR_rot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T10:16:45.682422+00:00
-- url     : https://prove2.me/submissions/a89f444e-fe68-4a85-a59a-4017614c0f13

import Definitions.hex_55.hex_68.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTRRotCut
import Definitions.hex_b1.hex_cc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTCHolPhaseRel
import Definitions.hex_a7.hex_db.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTRRMatFrom
import Theorems.hex_b8.hex_0e.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_RRMat_normSq_rot

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.Gauge Formalism.FourierDecayAlt.P.CutMP.Gauge.GC
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.RRMat
namespace Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.RRMat
theorem _root_.solution (k : ℕ) (TT : ℝ) (ζ : ℂ) (φ : ℝ) :
    wR k TT (ζ * Complex.exp ((φ : ℂ) * Complex.I)) = wR k TT ζ := by
  unfold wR
  rw [normSq_rot]
end Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.RRMat
