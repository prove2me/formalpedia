-- Prove2me | solution 1 for star_of_inv
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:14:57.005494+00:00
-- url     : https://prove2.me/submissions/5e10fac0-5cf1-42e3-adec-d5ebd2d870e1

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Theorems.hex_0a.hex_e0.Thm_commute_of_inv

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open Complex
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {W : E →L[ℂ] E}
theorem _root_.solution {R : Type*} [Ring R] [StarRing R] {W X : R} (hWW : star W * W = 1)
    (h1 : (1 - W) * X = 1) (h2 : X * (1 - W) = 1) : star X = -(X * W) := by
  have hc := commute_of_inv h1 h2
  have hl : star X * (1 - star W) = 1 := by
    have := congrArg star h1
    rw [star_mul, star_sub, star_one] at this
    exact this
  have hr : (1 - star W) * -(X * W) = 1 := by
    calc (1 - star W) * -(X * W) = -(X * W) + star W * (W * X) := by rw [hc]; noncomm_ring
      _ = -(X * W) + X := by rw [← mul_assoc, hWW, one_mul]
      _ = X * (1 - W) := by noncomm_ring
      _ = 1 := h2
  calc star X = star X * ((1 - star W) * -(X * W)) := by rw [hr, mul_one]
    _ = (star X * (1 - star W)) * -(X * W) := by rw [mul_assoc]
    _ = -(X * W) := by rw [hl, one_mul]
