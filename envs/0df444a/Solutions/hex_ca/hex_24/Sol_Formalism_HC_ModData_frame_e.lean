-- Prove2me | solution 1 for Formalism.HC.ModData.frame_e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T07:30:16.799627+00:00
-- url     : https://prove2.me/submissions/bd1d86c3-2cce-4b33-b795-62f1a69a221f

import Definitions.hex_48.hex_f9.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_InertiaGaloisSymmetry_OfCharFrame
import Definitions.hex_c6.hex_2c.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_InertiaGaloisSymmetry_AnyFrame

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.HC
open Formalism.FrobeniusOrbits
attribute [instance] ModData.grp
open Formalism.HC.ModData
variable (D : ModData)
namespace Formalism.HC.ModData
theorem _root_.solution : D.frame.e = D.e := rfl
end Formalism.HC.ModData
