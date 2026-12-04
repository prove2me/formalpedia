-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.RRMat.exists_ann
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T10:15:13.103934+00:00
-- url     : https://prove2.me/submissions/80e47ae1-2376-48cc-8174-b1dbca9a5c56

import Definitions.hex_55.hex_68.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTRRotCut
import Definitions.hex_b1.hex_cc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTCHolPhaseRel
import Definitions.hex_a7.hex_db.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTRRMatFrom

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
theorem _root_.solution (P : M.Par) : ∃ ζ : ℂ, P.TT < Complex.normSq ζ := by
  refine ⟨((|P.TT| + 1 : ℝ) : ℂ), ?_⟩
  rw [Complex.normSq_ofReal]
  nlinarith [abs_nonneg P.TT, le_abs_self P.TT]
end Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.RRMat
