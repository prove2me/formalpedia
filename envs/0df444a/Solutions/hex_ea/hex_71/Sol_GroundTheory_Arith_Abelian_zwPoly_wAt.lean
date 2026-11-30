-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.zwPoly_wAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T07:38:41.298309+00:00
-- url     : https://prove2.me/submissions/e680851e-7eab-492d-aacf-dab9a84fc711

import Mathlib
import Definitions.hex_cc.hex_80.Def_GroundTheory_LocalFields_FormalGroups_Basics
import Definitions.hex_a5.hex_57.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_FormalGroup
import Theorems.hex_8f.hex_ea.Thm_GroundTheory_Arith_Abelian_zwPoly_formalW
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
theorem _root_.solution {τ : Type*} {u : MvPowerSeries τ R} (hu : MvPowerSeries.constantCoeff u = 0) :
    zwPoly (W.map MvPowerSeries.C) u (wAt W u) = 0 := by
  have hs := PowerSeries.HasSubst.of_constantCoeff_zero hu
  have := congrArg (PowerSeries.substAlgHom (R := R) hs) (zwPoly_formalW W)
  rw [map_zero] at this
  rw [← this]
  simp only [zwPoly, map_add, map_sub, map_mul, map_pow]
  simp [PowerSeries.coe_substAlgHom, PowerSeries.subst_X hs, wAt]
end GroundTheory.Arith.Abelian
