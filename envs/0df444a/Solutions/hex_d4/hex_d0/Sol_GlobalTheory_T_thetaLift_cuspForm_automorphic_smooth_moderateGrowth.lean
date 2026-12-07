-- Prove2me | solution 1 for GlobalTheory.T.thetaLift_cuspForm_automorphic_smooth_moderateGrowth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T00:53:27.654284+00:00
-- url     : https://prove2.me/submissions/acd66eca-cd94-4243-a181-3ce781a94b27

import Mathlib
import Definitions.hex_71.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaLiftCuspFormAutomorphicSmoothModerateGrowth
import Definitions.hex_18.hex_c9.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_RapidDecayLift
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_95.hex_04.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaLiftCuspFormAutomorphicSmoothModerateGrowthStatement
import Theorems.hex_c9.hex_60.Thm_GlobalTheory_Chain_LiftReg_liftProps_obj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory NumberField Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.Published.CuspRapidDecay → ∀ D : D7, GlobalTheory.IndefiniteRowSideFullHecke.RapidDecayLift.LiftProps D := by
  first | exact @GlobalTheory.Chain.LiftReg.liftProps_obj | exact GlobalTheory.Chain.LiftReg.liftProps_obj | (intros; apply GlobalTheory.Chain.LiftReg.liftProps_obj <;> assumption)
end _root_.GlobalTheory.T
