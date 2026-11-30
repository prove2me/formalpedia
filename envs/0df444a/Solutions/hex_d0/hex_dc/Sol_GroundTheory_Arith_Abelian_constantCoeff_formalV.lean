-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.constantCoeff_formalV
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T06:29:55.026779+00:00
-- url     : https://prove2.me/submissions/7a2048d3-6b61-41ff-8dce-d89e929ede2b

import Mathlib
import Definitions.hex_cc.hex_80.Def_GroundTheory_LocalFields_FormalGroups_Basics
import Definitions.hex_a5.hex_57.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_FormalGroup
import Theorems.hex_7b.hex_59.Thm_GroundTheory_Arith_Abelian_vStep_formalV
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
theorem _root_.solution : constantCoeff (formalV W) = 1 := by
  conv_lhs => rw [← vStep_formalV]
  simp [vStep]
end GroundTheory.Arith.Abelian
