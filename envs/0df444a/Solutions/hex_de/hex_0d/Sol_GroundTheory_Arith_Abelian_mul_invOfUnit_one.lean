-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.mul_invOfUnit_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T06:21:55.694056+00:00
-- url     : https://prove2.me/submissions/4f5119ab-9498-4f65-928f-bb20c6efaa7f

import Mathlib
import Definitions.hex_cc.hex_80.Def_GroundTheory_LocalFields_FormalGroups_Basics
import Definitions.hex_a5.hex_57.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_FormalGroup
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
theorem _root_.solution {σ : Type*} {φ : MvPowerSeries σ R} (h : MvPowerSeries.constantCoeff φ = 1) :
    φ * MvPowerSeries.invOfUnit φ 1 = 1 :=
  MvPowerSeries.mul_invOfUnit φ 1 (by simp [h])
end GroundTheory.Arith.Abelian
