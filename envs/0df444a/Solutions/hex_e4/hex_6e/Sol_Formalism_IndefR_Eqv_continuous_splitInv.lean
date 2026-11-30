-- Prove2me | solution 1 for Formalism.IndefR.Eqv.continuous_splitInv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T18:52:15.138445+00:00
-- url     : https://prove2.me/submissions/02b23795-2c24-490e-9771-432833e11691

import Definitions.hex_01.hex_12.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_AtTauExUniqueHolds
import Definitions.hex_89.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_ContinuousSplitInv
import Theorems.hex_24.hex_fb.Thm_Formalism_IndefR_Eqv_continuous_splitEquiv_symm
import Theorems.hex_50.hex_13.Thm_Formalism_IndefR_Eqv_splitEquiv_symm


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
namespace Formalism.IndefR.Eqv
theorem _root_.solution : Continuous (splitInv D) := by
  rw [← splitEquiv_symm]; exact continuous_splitEquiv_symm D
end Formalism.IndefR.Eqv
