-- Prove2me | solution 1 for Formalism.HC.ModData.ord_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T07:23:06.549953+00:00
-- url     : https://prove2.me/submissions/67638266-fcc4-4858-b0ec-1b9fcad323cc

import Definitions.hex_48.hex_f9.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_InertiaGaloisSymmetry_OfCharFrame
import Definitions.hex_c6.hex_2c.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_InertiaGaloisSymmetry_AnyFrame
import Theorems.hex_80.hex_1f.Thm_Formalism_HC_Frame_ofGroup_ord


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
theorem _root_.solution : D.frame.ord = Nat.card D.R := by
  rw [frame, Frame.ofGroup_ord, ← Nat.card_eq_fintype_card]
  rfl
end Formalism.HC.ModData
