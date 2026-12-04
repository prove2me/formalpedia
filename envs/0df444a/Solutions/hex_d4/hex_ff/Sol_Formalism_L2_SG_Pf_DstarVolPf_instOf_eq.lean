-- Prove2me | solution 1 for Formalism.L2.SG.Pf.DstarVolPf.instOf_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T22:58:31.070879+00:00
-- url     : https://prove2.me/submissions/530da9c4-99ae-4ecc-9930-286a1eac3286

import Mathlib
import Definitions.hex_05.hex_aa.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirVolumeRatios_VolumeClassRepresentatives_ZsCovMeas
import Definitions.hex_e7.hex_c6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_RowDictPf
import Definitions.hex_cc.hex_16.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_DstarIdxPf
import Definitions.hex_31.hex_01.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_UnimodInst
import Definitions.hex_84.hex_ba.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FiniteLevelVolumeOfMeasure
import Definitions.hex_e6.hex_b5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_DstarVolPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.DstarVolPf
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge
  Formalism.L2.Theta
open scoped ENNReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7)
namespace Formalism.L2.SG.Pf.DstarVolPf
theorem _root_.solution : Formalism.L2.SG.InstExistsPf.instOf D = Formalism.IndefR.Eqv.UI.instV (frOf D) := rfl
end Formalism.L2.SG.Pf.DstarVolPf
