-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.two_le_order_thirdZ_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T07:51:42.316145+00:00
-- url     : https://prove2.me/submissions/069507e4-c4d1-480e-8b32-b78b797d1b55

import Mathlib
import Definitions.hex_cc.hex_80.Def_GroundTheory_LocalFields_FormalGroups_Basics
import Definitions.hex_a5.hex_57.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_FormalGroup
import Theorems.hex_56.hex_ed.Thm_GroundTheory_Arith_Abelian_le_order_mul_of_le_left
import Theorems.hex_fb.hex_c7.Thm_GroundTheory_Arith_Abelian_two_le_order_secantA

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
theorem _root_.solution :
    (2 : ℕ∞) ≤ MvPowerSeries.order (thirdZ W - (-MvPowerSeries.X 0 - MvPowerSeries.X 1)) := by
  have e : thirdZ W - (-MvPowerSeries.X 0 - MvPowerSeries.X 1) =
      -(secantA (W.map MvPowerSeries.C) (addSlope W) (addIntercept W) *
        MvPowerSeries.invOfUnit (secantB (W.map MvPowerSeries.C) (addSlope W)) 1) := by
    rw [thirdZ]; ring
  rw [e, MvPowerSeries.order_neg]
  exact le_order_mul_of_le_left _ (two_le_order_secantA W)
end GroundTheory.Arith.Abelian
