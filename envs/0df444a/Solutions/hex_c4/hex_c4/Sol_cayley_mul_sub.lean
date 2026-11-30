-- Prove2me | solution 1 for cayley_mul_sub
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:14:58.711586+00:00
-- url     : https://prove2.me/submissions/5487047f-5d34-48e0-a9ee-70a092247d44

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Theorems.hex_f8.hex_be.Thm_sub_mul_inverse
public import Theorems.hex_19.hex_23.Thm_commute_inverse

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open Complex
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {W : E →L[ℂ] E}
omit [CompleteSpace E]
theorem _root_.solution (hW : IsUnit (1 - W)) : (1 - W) * cayley W = I • (1 + W) := by
  have hc := commute_inverse hW
  unfold cayley
  rw [mul_smul_comm]
  congr 1
  calc (1 - W) * ((1 + W) * Ring.inverse (1 - W)) =
      (1 + W) * ((1 - W) * Ring.inverse (1 - W)) := by
        have : (1 - W) * (1 + W) = (1 + W) * (1 - W) := by noncomm_ring
        rw [← mul_assoc, this, mul_assoc]
    _ = 1 + W := by rw [sub_mul_inverse hW, mul_one]
