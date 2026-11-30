-- Prove2me | solution 1 for Formalism.IndefR.Eqv.matA_unitary
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T12:59:55.061453+00:00
-- url     : https://prove2.me/submissions/f9a9e140-ca69-49e8-b0ff-2aa33e6ef9cc

import Definitions.hex_30.hex_87.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_InfFam
import Definitions.hex_82.hex_65.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_ContinuousTensMap
import Definitions.hex_01.hex_12.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_AtTauExUniqueHolds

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
namespace Formalism.IndefR.Eqv
theorem _root_.solution (h : GA D V) :
    Formalism.UG.cT (sigR (AF D.host.F) D.sp.cm.sig) (matA D V h) * JR (AF D.host.F) V.gram * matA D V h =
      JR (AF D.host.F) V.gram := by
  exact h.2
end Formalism.IndefR.Eqv
