-- Prove2me | solution 1 for Formalism.L2.Ker.Cd.PairingIndexBounds.Eq.J.cay_inj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-10T21:00:29.989629+00:00
-- url     : https://prove2.me/submissions/3b986924-664d-4ccf-9e47-d4ca4ea5c3b7

import Definitions.hex_0c.hex_20.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_ColumnDataEquations_MemSmulLat
import Definitions.hex_f9.hex_22.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_ColumnDataEquations_JNormOne
import Theorems.hex_27.hex_5b.Thm_Formalism_L2_Ker_Cd_PairingIndexBounds_Eq_J_one_sub_ne
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical Polynomial
open Formalism Formalism.L2 Formalism.L2.Ker Formalism.L2.Ker.Cd Formalism.L2.Ker.Cd.PairingIndexBounds Formalism.L2.Ker.Cd.PairingIndexBounds.Eq Formalism.L2.Ker.Cd.PairingIndexBounds.Eq.J
open Formalism.L2.PairingIndexBounds.Eq.J Formalism.L2.PairingIndexBounds.Eq Formalism.L2.PairingIndexBounds
variable {E : Type} [Field E] [CharZero E] [StarRing E]
namespace Formalism.L2.Ker.Cd.PairingIndexBounds.Eq.J
theorem _root_.solution (s : E) (hs : star s = -s) (hs0 : s ≠ 0) : Function.Injective (cay s) := by
  intro a b hab
  unfold cay at hab
  have ha1 := one_sub_ne s hs a
  have hb1 := one_sub_ne s hs b
  rw [div_eq_div_iff ha1 hb1] at hab
  have h0 : ((a:E) - b) * s * 2 = 0 := by linear_combination hab
  have hab' : ((a:E) - b) = 0 := by
    rcases mul_eq_zero.mp h0 with h | h
    · rcases mul_eq_zero.mp h with h | h
      · exact h
      · exact absurd h hs0
    · exact absurd h two_ne_zero
  exact_mod_cast sub_eq_zero.mp hab'
end Formalism.L2.Ker.Cd.PairingIndexBounds.Eq.J
