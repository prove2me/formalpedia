-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.map_C_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T07:14:13.998076+00:00
-- url     : https://prove2.me/submissions/1951a8bc-444c-4726-b246-bf25aca8ffab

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
variable {S : Type*} [CommRing S] (f : R →+* S)
namespace GroundTheory.Arith.Abelian
theorem _root_.solution : (W.map MvPowerSeries.C).map (MvPowerSeries.map (σ := Fin 2) f) =
    (W.map f).map MvPowerSeries.C := by
  rw [WeierstrassCurve.map_map, WeierstrassCurve.map_map]
  congr 1
  ext a : 1
  simp
end GroundTheory.Arith.Abelian
