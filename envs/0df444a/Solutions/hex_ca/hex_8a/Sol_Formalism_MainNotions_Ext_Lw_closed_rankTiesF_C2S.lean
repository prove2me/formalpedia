-- Prove2me | solution 1 for Formalism.MainNotions.Ext.Lw.closed_rankTiesF_C2S
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-10T10:18:41.888517+00:00
-- url     : https://prove2.me/submissions/469dadfc-b347-4cb4-b1e6-51fec34e374a

import Definitions.hex_ff.hex_28.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_RankConditionsOfLayerTwo
import Definitions.hex_a2.hex_86.Def_Formalism_LocalToGlobal_ClassS
import Definitions.hex_eb.hex_f3.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_ClosedRankTiesFC2S
import Theorems.hex_f5.hex_48.Thm_Formalism_MainNotions_Ext_Lw_rankTiesF_of_C2S

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Ext Formalism.MainNotions.Ext.Lw
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.L2.Forms Formalism.BasicNotions
open scoped TensorProduct
namespace Formalism.MainNotions.Ext.Lw
theorem _root_.solution : Closed Formalism.L2.LinkedFamiliesLevelClass fun Fm _ => RankTiesF Fm :=
  ⟨1, one_pos, fun _ _ _ => ⟨⟨0, fun _ => 0, fun _ => 0, fun _ => 0⟩, fun Fm _ hC _ => rankTiesF_of_C2S Fm hC⟩⟩
end Formalism.MainNotions.Ext.Lw
