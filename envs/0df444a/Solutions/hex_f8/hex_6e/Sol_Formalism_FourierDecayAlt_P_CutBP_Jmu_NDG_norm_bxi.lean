-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutBP.Jmu.NDG.norm_bxi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T15:30:11.143487+00:00
-- url     : https://prove2.me/submissions/47a8dc8f-3256-4456-9e67-6fc3197234fd

import Definitions.hex_16.hex_37.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNormDegGCut
import Definitions.hex_47.hex_20.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormDiagonalEntryDilationGeneratorLeOne
import Definitions.hex_9e.hex_70.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExistsAuxiliaryXi
import Definitions.hex_c6.hex_e3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DilationScalesHeisenbergMeasure
import Definitions.hex_23.hex_14.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RegularisedPairingViaPhase
import Definitions.hex_88.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralAeConvergenceContinuity
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Definitions.hex_85.hex_41.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNormDegGBetaInfAbs

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP Formalism.FourierDecayAlt.P.CutBP.Jmu Formalism.FourierDecayAlt.P.CutBP.Jmu.NDG
open Formalism.FourierDecayAlt.B
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
namespace Formalism.FourierDecayAlt.P.CutBP.Jmu.NDG
theorem _root_.solution (la la' : X → ℝ) (τ : ℝ × ℝ) (p : X) : ‖bxi la la' τ p‖ = 1 := by
  unfold bxi
  rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
end Formalism.FourierDecayAlt.P.CutBP.Jmu.NDG
