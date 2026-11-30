-- Prove2me | solution 1 for SoberonConvexBody.Tensors.inactive_column_of_three_active
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:33:29.472134+00:00
-- url     : https://prove2.me/submissions/0f27f1a4-9322-4aee-a740-44d902704c4b

import Definitions.hex_79.hex_69.Def_SoberonConvexBody_TensorDefs
import Definitions.hex_b2.hex_ee.Def_SoberonConvexBody_TensorZeroAlgebra
import Theorems.hex_10.hex_0b.Thm_SoberonConvexBody_Tensors_A_zero
attribute [local simp] SoberonConvexBody.Tensors.A_zero



set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.Tensors
namespace SoberonConvexBody.Tensors
theorem _root_.solution
    (a b c m03 m13 m23 : Real)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (h013 : a * m13 + b * m03 = 0)
    (h023 : a * m23 + c * m03 = 0)
    (h123 : b * m23 + c * m13 = 0) :
    m03 = 0 /\ m13 = 0 /\ m23 = 0 := by
  have hprod : (2 * b * c) * m03 = 0 := by
    calc
      (2 * b * c) * m03 =
          c * (a * m13 + b * m03) + b * (a * m23 + c * m03) -
            a * (b * m23 + c * m13) := by ring
      _ = 0 := by rw [h013, h023, h123] <;> ring
  have hz : m03 = 0 := (mul_eq_zero.mp hprod).resolve_left
    (mul_ne_zero (mul_ne_zero (by norm_num) hb) hc)
  have hz13 : a * m13 = 0 := by simpa [hz] using h013
  have hz23 : a * m23 = 0 := by simpa [hz] using h023
  exact ⟨hz, (mul_eq_zero.mp hz13).resolve_left ha,
    (mul_eq_zero.mp hz23).resolve_left ha⟩
end SoberonConvexBody.Tensors
