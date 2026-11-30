-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.map_formalV
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T07:36:29.241826+00:00
-- url     : https://prove2.me/submissions/7a6b3016-f390-4ec9-8bff-7f4ce4aa54eb

import Mathlib
import Definitions.hex_cc.hex_80.Def_GroundTheory_LocalFields_FormalGroups_Basics
import Definitions.hex_a5.hex_57.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_FormalGroup
import Theorems.hex_7b.hex_59.Thm_GroundTheory_Arith_Abelian_vStep_formalV
import Theorems.hex_b1.hex_d2.Thm_GroundTheory_Arith_Abelian_eq_formalV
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
theorem _root_.solution {S : Type*} [CommRing S] (f : R →+* S) :
    (formalV W).map f = formalV (W.map f) := by
  refine eq_formalV _ ?_
  conv_rhs => rw [← vStep_formalV]
  simp [vStep]
end GroundTheory.Arith.Abelian
