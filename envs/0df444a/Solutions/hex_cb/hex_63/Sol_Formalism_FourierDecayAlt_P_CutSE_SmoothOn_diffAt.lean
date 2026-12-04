-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutSE.SmoothOn.diffAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T06:22:34.142527+00:00
-- url     : https://prove2.me/submissions/c0fcf582-85b6-40c6-8625-dad2f88400ce

import Definitions.hex_09.hex_48.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSE2
import Definitions.hex_01.hex_bc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExpansionSiteZeroInduction

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped Matrix
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutSE
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P5.HerA Formalism.FourierDecayAlt.P5.HerB Formalism.FourierDecayAlt.P5.HerC
  Formalism.FourierDecayAlt.P5.HerD
namespace Formalism.FourierDecayAlt.P.CutSE
namespace SmoothOn
theorem _root_.solution {f : ℂ → ℂ} (hf : SmoothOn f) {t : ℂ} (ht : t ≠ 0) : DifferentiableAt ℝ f t := ((hf 1).contDiffAt (isOpen_ne.mem_nhds ht)).differentiableAt (by norm_num)
end SmoothOn
end Formalism.FourierDecayAlt.P.CutSE
