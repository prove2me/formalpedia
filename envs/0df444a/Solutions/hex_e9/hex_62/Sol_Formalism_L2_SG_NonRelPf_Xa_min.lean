-- Prove2me | solution 1 for Formalism.L2.SG.NonRelPf.Xa_min
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T19:21:44.081137+00:00
-- url     : https://prove2.me/submissions/c6776d22-9d23-421f-b76e-d69f269a620f

import Mathlib
import Definitions.hex_17.hex_33.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BlockEnds
import Definitions.hex_85.hex_34.Def_Formalism_SharpRestriction_CuspSpanNormBounds_IsPrimitiveSub
import Definitions.hex_87.hex_7e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LieAveraging_LiePowRPerp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions.S
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.NonRelPf
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T : E}
attribute [local instance] qMod
variable (F : FlagG S r T)
namespace Formalism.L2.SG.NonRelPf
theorem _root_.solution (a : ℕ) : F.Xa a = F.Xa (min a r) := by
  rcases le_total a r with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right h, Xa_ge F h, Xa_ge F le_rfl]
end Formalism.L2.SG.NonRelPf
