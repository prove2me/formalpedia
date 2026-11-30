-- Prove2me | solution 2 for SoberonConvexBody.Tensors.inactive_column_of_three_active
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-29T23:40:30.002917+00:00
-- url     : https://prove2.me/submissions/f6cea6d8-e191-4c67-8708-57e63d87cee6

import Definitions.hex_79.hex_69.Def_SoberonConvexBody_TensorDefs
import Definitions.hex_b2.hex_ee.Def_SoberonConvexBody_TensorZeroAlgebra
import Mathlib.Tactic

set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.Tensors
theorem _root_.solution
    (a b c m03 m13 m23 : Real)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (h013 : a * m13 + b * m03 = 0)
    (h023 : a * m23 + c * m03 = 0)
    (h123 : b * m23 + c * m13 = 0) :
    m03 = 0 /\ m13 = 0 /\ m23 = 0  := by
  have h1 : a * m13 = -(b * m03) := by linarith
  have h2 : a * m23 = -(c * m03) := by linarith
  have h3 : (2 * b * c) * m03 = 0 := by linear_combination b * h023 + c * h013 - a * h123
  have m0 : m03 = 0 := by
    rcases mul_eq_zero.1 h3 with h | h
    · exact absurd h (mul_ne_zero (mul_ne_zero two_ne_zero hb) hc)
    · exact h
  subst m0
  simp at h013 h023
  exact ⟨rfl, h013.resolve_left ha, h023.resolve_left ha⟩

