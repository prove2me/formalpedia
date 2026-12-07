-- Prove2me | solution 1 for GlobalTheory.Chain.LiftReg.liftProps_obj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T00:26:55.750762+00:00
-- url     : https://prove2.me/submissions/4a1ae436-7fc9-4ee5-8b5e-6ed92890a086

import Mathlib
import Definitions.hex_6a.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CuspRapidDecayOfSobolev
import Definitions.hex_49.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaKernelModerateGrowthWithSeminormsStatement
import Definitions.hex_18.hex_c9.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_RapidDecayLift
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_71.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaLiftCuspFormAutomorphicSmoothModerateGrowth
import Theorems.hex_be.hex_bf.Thm_GlobalTheory_Chain_LiftReg_liftProps_of_rapidDecay
import Theorems.hex_ed.hex_05.Thm_GlobalTheory_T_thetaKernel_moderateGrowth_with_seminorms


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum
open GlobalTheory GlobalTheory.Chain GlobalTheory.Chain.LiftReg
namespace GlobalTheory.Chain.LiftReg
theorem _root_.solution : GlobalTheory.Published.CuspRapidDecay → ∀ D : D7, GlobalTheory.IndefiniteRowSideFullHecke.RapidDecayLift.LiftProps D :=
  fun hP D => liftProps_of_rapidDecay hP D (GlobalTheory.T.thetaKernel_moderateGrowth_with_seminorms D)
end GlobalTheory.Chain.LiftReg
