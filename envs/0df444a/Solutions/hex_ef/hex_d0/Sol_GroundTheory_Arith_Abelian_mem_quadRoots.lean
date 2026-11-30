-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.mem_quadRoots
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T12:33:22.125846+00:00
-- url     : https://prove2.me/submissions/e8574305-7c94-42cb-808e-baec5e521745

import Mathlib
import Definitions.hex_af.hex_05.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeronLine
import Definitions.hex_f9.hex_8c.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeronBound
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
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
open WeierstrassCurve WeierstrassCurve.Affine IsLocalRing Polynomial
noncomputable section
variable {k : Type*} [Field k] [DecidableEq k]
namespace GroundTheory.Arith.Abelian
theorem _root_.solution {a b c t : k} (ha : a ≠ 0) (h : a * t ^ 2 + b * t + c = 0) :
    t ∈ quadRoots a b c := by
  unfold quadRoots
  rw [Multiset.mem_toFinset, mem_roots']
  refine ⟨fun h0 => ?_, by simp [h]⟩
  have := congrArg natDegree h0
  rw [natDegree_quadratic ha, natDegree_zero] at this
  exact absurd this (by norm_num)
end GroundTheory.Arith.Abelian
