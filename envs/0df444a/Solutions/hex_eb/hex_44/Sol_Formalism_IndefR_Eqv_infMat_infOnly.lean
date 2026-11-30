-- Prove2me | solution 1 for Formalism.IndefR.Eqv.infMat_infOnly
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T13:48:17.630303+00:00
-- url     : https://prove2.me/submissions/bc14ffdf-12f0-408f-9b4a-b89dd70b887a

import Definitions.hex_01.hex_12.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_AtTauExUniqueHolds
import Definitions.hex_89.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_ContinuousSplitInv
import Theorems.hex_fd.hex_12.Thm_Formalism_IndefR_Eqv_infMat_famH

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta NumberField Matrix
open scoped TensorProduct
open Formalism Formalism.IndefR Formalism.IndefR.Eqv
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 200000
open Classical
variable (D : D7)
variable (V : HSp D)
variable (V : HSp D)
namespace Formalism.IndefR.Eqv
theorem _root_.solution (h : GA D V) (τ : D.what₂.Tau) :
    infMat D.sp.cm.sig V.gram (thetaC D τ) (infOnly D V h) = infMat D.sp.cm.sig V.gram (thetaC D τ) h :=
  infMat_famH D V _ _ τ
end Formalism.IndefR.Eqv
