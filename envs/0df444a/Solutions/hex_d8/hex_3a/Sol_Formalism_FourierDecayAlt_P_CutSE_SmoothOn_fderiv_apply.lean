-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutSE.SmoothOn.fderiv_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T09:49:04.406742+00:00
-- url     : https://prove2.me/submissions/d3576a6c-25e7-440f-9876-dc35df5378d6

import Definitions.hex_09.hex_48.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSE2
import Definitions.hex_01.hex_bc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExpansionSiteZeroInduction
import Theorems.hex_65.hex_62.Thm_Formalism_FourierDecayAlt_P_StationaryPhaseModel_Sym_clm_apply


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
theorem _root_.solution {f : ℂ → ℂ} (hf : SmoothOn f) (v : ℂ) : SmoothOn (fun t => fderiv ℝ f t v) := by
  intro n
  have h1 : ContDiffOn ℝ n (fun y => fderiv ℝ f y) {t | t ≠ 0} :=
    (hf (n + 1)).fderiv_of_isOpen isOpen_ne (by push_cast; exact le_rfl)
  exact h1.clm_apply contDiffOn_const
end SmoothOn
end Formalism.FourierDecayAlt.P.CutSE
