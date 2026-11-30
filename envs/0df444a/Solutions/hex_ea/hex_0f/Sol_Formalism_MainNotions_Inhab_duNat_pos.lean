-- Prove2me | solution 1 for Formalism.MainNotions.Inhab.duNat_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T16:45:50.078365+00:00
-- url     : https://prove2.me/submissions/c1db5f13-45f3-4379-9d79-25aeacf7c6d4

import Definitions.hex_8f.hex_6e.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_GapAtLeast
import Definitions.hex_61.hex_48.Def_Formalism_SharpRestriction_InertJacobiLevels_ExtraNum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Inhab
open Formalism.BasicNotions Formalism.MainNotions.StandardLattice Finset
namespace Formalism.MainNotions.Inhab
theorem _root_.solution (hM : MassIntegral) {R : Ranks} (H : Host R) (hH : GSplit H) {Tau : Type} [Fintype Tau]
    (hc : Tau → HCParam R) : 0 < duNat hM H hH hc := (exists_duStarH hM H hH hc).choose_spec.1
end Formalism.MainNotions.Inhab
