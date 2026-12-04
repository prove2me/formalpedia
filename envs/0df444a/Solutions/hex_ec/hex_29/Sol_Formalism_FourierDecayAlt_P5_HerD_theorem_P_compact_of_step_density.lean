-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P5.HerD.theorem_P_compact_of_step_density
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T13:26:15.822702+00:00
-- url     : https://prove2.me/submissions/b14d557f-c1f2-4b77-8795-ae10fd55bd0c

import Definitions.hex_d5.hex_50.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TheoremPCompactOfTransportSite
import Definitions.hex_db.hex_80.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TheoremPCompactOfStepDensity
import Theorems.hex_73.hex_ac.Thm_Formalism_FourierDecayAlt_P5_HerD_stepDensCptAll_of_levT
import Theorems.hex_a2.hex_43.Thm_Formalism_FourierDecayAlt_P5_HerC_thmPActualCpt_of_outer
import Theorems.hex_c6.hex_59.Thm_Formalism_FourierDecayAlt_P5_HerD_formIntOuterCpt_of_levT
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT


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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P5.HerD
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P5.HerA Formalism.FourierDecayAlt.P5.HerB Formalism.FourierDecayAlt.P5.HerC
namespace Formalism.FourierDecayAlt.P5.HerD
theorem _root_.solution (hT : Formalism.FourierDecayAlt.P.PTie.LevTransportHer) (h0 : StepExp0) : ThmPActualCpt :=
  thmPActualCpt_of_outer (stepDensCptAll_of_levT hT h0) (formIntOuterCpt_of_levT hT)
end Formalism.FourierDecayAlt.P5.HerD
