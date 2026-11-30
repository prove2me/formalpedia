-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.two_le_order_addIntercept
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T07:30:29.56738+00:00
-- url     : https://prove2.me/submissions/d8a71ed7-5a27-41aa-9b1e-4cf91618a8f1

import Mathlib
import Definitions.hex_cc.hex_80.Def_GroundTheory_LocalFields_FormalGroups_Basics
import Definitions.hex_a5.hex_57.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_FormalGroup
import Theorems.hex_96.hex_5f.Thm_GroundTheory_Arith_Abelian_le_order_add_of_le
import Theorems.hex_56.hex_ed.Thm_GroundTheory_Arith_Abelian_le_order_mul_of_le_left
import Theorems.hex_84.hex_7c.Thm_GroundTheory_Arith_Abelian_two_le_order_addSlope
import Theorems.hex_20.hex_02.Thm_GroundTheory_Arith_Abelian_two_le_order_wAt_X

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
open PowerSeries
noncomputable section
variable {R : Type*} [CommRing R] (W : WeierstrassCurve R)
variable {τ : Type*}
namespace GroundTheory.Arith.Abelian
theorem _root_.solution : (2 : ℕ∞) ≤ MvPowerSeries.order (addIntercept W) := by
  rw [addIntercept, sub_eq_add_neg]
  refine le_order_add_of_le (two_le_order_wAt_X W 0) ?_
  rw [MvPowerSeries.order_neg]
  exact le_order_mul_of_le_left _ (two_le_order_addSlope W)
end GroundTheory.Arith.Abelian
