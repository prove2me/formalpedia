-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Rec.modelXi_of_parts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T00:52:27.795286+00:00
-- url     : https://prove2.me/submissions/0a184ae7-d709-4ac6-b484-a72dacd2ba66

import Definitions.hex_38.hex_70.Def_Formalism_LocalToGlobal_PairingIndexBounds_HalvesRecursion_BoundedHalfModels_Assemble
import Definitions.hex_96.hex_7e.Def_Formalism_LocalToGlobal_PairingIndexBounds_HalvesRecursion_BoundedHalfModels_AdicBoxOpenness_ClosureCharacterHolds
import Definitions.hex_76.hex_62.Def_Formalism_LocalToGlobal_PairingIndexBounds_HalvesRecursion_ModelXiAll
import Definitions.hex_f8.hex_82.Def_Formalism_LocalToGlobal_PairingIndexBounds_HalvesRecursion_BoundedHalfModels_ModelXiOfParts
import Theorems.hex_09.hex_8f.Thm_Formalism_L2_PairingIndexBounds_Rec_HalvesRec_of
import Theorems.hex_fc.hex_83.Thm_Formalism_L2_PairingIndexBounds_Rec_modelXi_all


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Rec
open Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity
namespace Formalism.L2.PairingIndexBounds.Rec
theorem _root_.solution (hA : HfIntRec) (hB : SelfDualRec) (D : Formalism.BasicNotions.D7) : Formalism.MainNotions.GL3Theta.modelXi D :=
  modelXi_all (HalvesRec_of hA hB) D
end Formalism.L2.PairingIndexBounds.Rec
