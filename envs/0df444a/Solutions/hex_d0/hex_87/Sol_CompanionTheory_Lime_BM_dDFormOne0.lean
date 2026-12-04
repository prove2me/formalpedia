-- Prove2me | solution 1 for CompanionTheory.Lime.BM.dDFormOne0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T18:45:51.588269+00:00
-- url     : https://prove2.me/submissions/fed5ddb8-c64d-42da-a391-24b2e1ad4121

import Definitions.hex_94.hex_43.Def_CompanionTheory_AutomorphicTheory_LocalBesselUniqueness_BesselModels_DoubleCosetBesselBoundOfGap
import Definitions.hex_9a.hex_a8.Def_CompanionTheory_HarishChandraModules_BesselParameterIntegrals_BesselOrbitConvolutions_FinalC
import Definitions.hex_d6.hex_41.Def_CompanionTheory_AutomorphicTheory_LocalBesselUniqueness_BesselModels_DoubleCosetBesselBoundOfGapConstantLe
import Theorems.hex_10.hex_50.Thm_CompanionTheory_D_Upq_BesselFunctionalConstruction_dDForm_scale


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset
open scoped InnerProductSpace
noncomputable section
open CompanionTheory CompanionTheory.Lime CompanionTheory.Lime.BM
open Formalism.BasicNotions Formalism.MainNotions.BridgeCS3d
namespace CompanionTheory.Lime.BM
theorem _root_.solution : DDFormOne := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hS =>
  CompanionTheory.D.Upq.BesselFunctionalConstruction.dDForm_scale hS
end CompanionTheory.Lime.BM
