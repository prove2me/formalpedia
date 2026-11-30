-- Prove2me | solution 2 for SoberonConvexBody.Tensors.inactive_column_of_two_active
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-29T23:40:31.301285+00:00
-- url     : https://prove2.me/submissions/a0f35610-24d2-4837-beed-5d9f418a518e

import Definitions.hex_79.hex_69.Def_SoberonConvexBody_TensorDefs
import Definitions.hex_b2.hex_ee.Def_SoberonConvexBody_TensorZeroAlgebra
import Mathlib.Tactic

set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.Tensors
theorem _root_.solution
    (a b m01 m02 m03 m12 m13 m23 : Real)
    (ha : a ≠ 0) (hb : b ≠ 0)
    (h023 : a * m23 = 0)
    (h012 : a * m12 + b * m02 = 0)
    (h013 : a * m13 + b * m03 = 0)
    (hB : (m01 + a * b) * m23 + m02 * m13 + m03 * m12 = 0) :
    (m02 = 0 /\ m12 = 0 /\ m23 = 0) \/
      (m03 = 0 /\ m13 = 0 /\ m23 = 0)  := by
  have h23 : m23 = 0 := (mul_eq_zero.1 h023).resolve_left ha
  subst h23
  have hb' : m02 * m13 + m03 * m12 = 0 := by linear_combination hB
  have key : m02 * m03 = 0 := by
    have : (2 * a * b) * (m02 * m03) = 0 := by
      linear_combination a * m02 * h013 + a * m03 * h012 - a * a * hb'
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h (mul_ne_zero (mul_ne_zero two_ne_zero ha) hb)
    · exact h
  rcases mul_eq_zero.1 key with h | h
  · left
    subst h
    simp at h012
    exact ⟨rfl, h012.resolve_left ha, rfl⟩
  · right
    subst h
    simp at h013
    exact ⟨rfl, h013.resolve_left ha, rfl⟩

