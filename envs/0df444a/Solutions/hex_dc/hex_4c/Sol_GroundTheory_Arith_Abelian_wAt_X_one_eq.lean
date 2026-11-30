-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.wAt_X_one_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T07:56:41.763564+00:00
-- url     : https://prove2.me/submissions/7520f16b-0e2b-4039-be48-21b0d9c7c764

import Mathlib
import Definitions.hex_cc.hex_80.Def_GroundTheory_LocalFields_FormalGroups_Basics
import Definitions.hex_a5.hex_57.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_FormalGroup
import Theorems.hex_bf.hex_04.Thm_GroundTheory_Arith_Abelian_X_sub_X_mul_divDiff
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
namespace GroundTheory.Arith.Abelian
theorem _root_.solution : wAt W (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) R) =
    addSlope W * MvPowerSeries.X 1 + addIntercept W := by
  have := X_sub_X_mul_divDiff (formalW W)
  simp only [wAt, addIntercept, addSlope]
  linear_combination (-1 : MvPowerSeries (Fin 2) R) * this
end GroundTheory.Arith.Abelian
