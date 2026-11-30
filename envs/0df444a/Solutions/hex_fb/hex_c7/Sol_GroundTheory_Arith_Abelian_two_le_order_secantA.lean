-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.two_le_order_secantA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T07:42:08.505211+00:00
-- url     : https://prove2.me/submissions/04cd59dc-8e36-4f2a-9c90-b1aa004e025e

import Mathlib
import Definitions.hex_cc.hex_80.Def_GroundTheory_LocalFields_FormalGroups_Basics
import Definitions.hex_a5.hex_57.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_FormalGroup
import Theorems.hex_96.hex_5f.Thm_GroundTheory_Arith_Abelian_le_order_add_of_le
import Theorems.hex_56.hex_ed.Thm_GroundTheory_Arith_Abelian_le_order_mul_of_le_left
import Theorems.hex_84.hex_7c.Thm_GroundTheory_Arith_Abelian_two_le_order_addSlope
import Theorems.hex_f1.hex_bb.Thm_GroundTheory_Arith_Abelian_two_le_order_addIntercept
import Theorems.hex_fc.hex_08.Thm_GroundTheory_LocalField_FormalGroup_Iso_ofIsUnit_hom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.LocalField.FormalGroup.Iso.ofIsUnit_hom



set_option autoImplicit false
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
open PowerSeries
noncomputable section
variable {R : Type*} [CommRing R] (W : WeierstrassCurve R)
variable {τ : Type*}
namespace GroundTheory.Arith.Abelian
theorem _root_.solution :
    (2 : ℕ∞) ≤ MvPowerSeries.order (secantA (W.map MvPowerSeries.C) (addSlope W) (addIntercept W)) := by
  have e : secantA (W.map MvPowerSeries.C) (addSlope W) (addIntercept W) =
      addSlope W * (MvPowerSeries.C W.a₁ + MvPowerSeries.C W.a₃ * addSlope W) +
      addIntercept W * (MvPowerSeries.C W.a₂ + 2 * MvPowerSeries.C W.a₄ * addSlope W +
        3 * MvPowerSeries.C W.a₆ * addSlope W ^ 2) := by
    simp only [secantA, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃,
      WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆]
    ring
  rw [e]
  exact le_order_add_of_le (le_order_mul_of_le_left _ (two_le_order_addSlope W))
    (le_order_mul_of_le_left _ (two_le_order_addIntercept W))
end GroundTheory.Arith.Abelian
