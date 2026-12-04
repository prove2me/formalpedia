-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Rec.modelXi_all
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T00:17:25.955649+00:00
-- url     : https://prove2.me/submissions/fe7e9421-a567-4352-b57d-5267655f7088

import Definitions.hex_98.hex_25.Def_Formalism_LocalToGlobal_PairingIndexBounds_HalvesRecursion_RecursiveLatticeMembership_ModelXiNZOf
import Definitions.hex_63.hex_55.Def_Formalism_LocalToGlobal_PairingIndexBounds_HalvesRecursion_RecursiveLatticeMembership_MemLamOfIff
import Definitions.hex_76.hex_62.Def_Formalism_LocalToGlobal_PairingIndexBounds_HalvesRecursion_ModelXiAll
import Theorems.hex_6d.hex_ae.Thm_Formalism_L2_PairingIndexBounds_Rec_discrNZ
import Theorems.hex_1e.hex_b1.Thm_Formalism_L2_PairingIndexBounds_Rec_modelXi_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Rec
namespace Formalism.L2.PairingIndexBounds.Rec
theorem _root_.solution (hH : HalvesRec) (D : Formalism.BasicNotions.D7) : Formalism.MainNotions.GL3Theta.modelXi D := modelXi_of hH D (discrNZ D)
end Formalism.L2.PairingIndexBounds.Rec
