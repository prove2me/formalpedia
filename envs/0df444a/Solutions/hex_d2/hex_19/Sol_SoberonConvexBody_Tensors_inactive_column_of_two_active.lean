-- Prove2me | solution 1 for SoberonConvexBody.Tensors.inactive_column_of_two_active
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:33:32.500593+00:00
-- url     : https://prove2.me/submissions/ce214829-5236-491c-a898-5abdacd357e6

import Definitions.hex_79.hex_69.Def_SoberonConvexBody_TensorDefs
import Definitions.hex_b2.hex_ee.Def_SoberonConvexBody_TensorZeroAlgebra
import Theorems.hex_10.hex_0b.Thm_SoberonConvexBody_Tensors_A_zero
attribute [local simp] SoberonConvexBody.Tensors.A_zero



set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.Tensors
namespace SoberonConvexBody.Tensors
theorem _root_.solution
    (a b m01 m02 m03 m12 m13 m23 : Real)
    (ha : a ≠ 0) (hb : b ≠ 0)
    (h023 : a * m23 = 0)
    (h012 : a * m12 + b * m02 = 0)
    (h013 : a * m13 + b * m03 = 0)
    (hB : (m01 + a * b) * m23 + m02 * m13 + m03 * m12 = 0) :
    (m02 = 0 /\ m12 = 0 /\ m23 = 0) \/
      (m03 = 0 /\ m13 = 0 /\ m23 = 0) := by
  have hz23 : m23 = 0 := (mul_eq_zero.mp h023).resolve_left ha
  have hcross : m02 * m13 + m03 * m12 = 0 := by
    simpa [hz23] using hB
  have hprod : (2 * b) * (m02 * m03) = 0 := by
    calc
      (2 * b) * (m02 * m03) =
          m02 * (a * m13 + b * m03) +
            m03 * (a * m12 + b * m02) -
            a * (m02 * m13 + m03 * m12) := by ring
      _ = 0 := by rw [h012, h013, hcross] <;> ring
  have hp : m02 * m03 = 0 := (mul_eq_zero.mp hprod).resolve_left
    (mul_ne_zero (by norm_num) hb)
  rcases mul_eq_zero.mp hp with hz02 | hz03
  · left
    have hh : a * m12 = 0 := by simpa [hz02] using h012
    exact ⟨hz02, (mul_eq_zero.mp hh).resolve_left ha, hz23⟩
  · right
    have hh : a * m13 = 0 := by simpa [hz03] using h013
    exact ⟨hz03, (mul_eq_zero.mp hh).resolve_left ha, hz23⟩
end SoberonConvexBody.Tensors
