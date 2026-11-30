-- Prove2me | solution 1 for PI.CntNotPosW.h_zp_ed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T19:18:58.005836+00:00
-- url     : https://prove2.me/submissions/f41ddd22-0d4d-47c4-bb08-7b84b395d217

import Mathlib
import Definitions.hex_17.hex_33.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BlockEnds
import Definitions.hex_8b.hex_d1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountPositivity_CardLeOfNegFamily
import Definitions.hex_17.hex_8f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountPositivity_HermFormAnisotropicOrthSecond
import Theorems.hex_ea.hex_09.Thm_PI_CntNotPosW_h_zero_swap
import Theorems.hex_23.hex_fb.Thm_PI_CntNotPosW_h_ed_zp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.CntNotPosW
open Matrix Formalism.BasicNotions Formalism.MainNotions.S
variable {E : Type} [Field E] [NumberField E] [StarRing E]
variable {S : HSpace E} {r : ℕ} {T T' : ℕ}
variable (F : FlagG S r (T : E)) (F' : FlagG S r (T' : E))
namespace PI.CntNotPosW
theorem _root_.solution (a : Fin r) : S.hT F'.z (ed F F' a) = 0 := by
  exact h_zero_swap _ (h_ed_zp F F' a)
end PI.CntNotPosW
