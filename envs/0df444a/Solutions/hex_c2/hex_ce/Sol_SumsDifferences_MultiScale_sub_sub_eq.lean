-- Prove2me | solution 1 for SumsDifferences.MultiScale.sub_sub_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:13:32.437217+00:00
-- url     : https://prove2.me/submissions/0c44919a-903b-4c15-973e-f0e25a9df6b4

module
public import Mathlib
public import Definitions.hex_c1.hex_04.Def_SumDifference_ThetaLocalization
public import Definitions.hex_8d.hex_b3.Def_SumDifference_ThetaMultiScaleCore

set_option autoImplicit true
@[expose] public section
public section
open Finset Pointwise
open SumsDifferences
open SumsDifferences.MultiScale
variable {G : Type*} [DecidableEq G] [AddCommGroup G]
namespace SumsDifferences.MultiScale
theorem _root_.solution (B : Finset G) (h : ℕ) :
    (h • B - h • B) - (h • B - h • B) - B = (2 * h) • B - (2 * h + 1) • B := by
  rw [sub_eq_add_neg (h • B - h • B) (h • B - h • B), neg_sub, sub_add_sub_comm, ← add_nsmul,
    sub_sub, ← succ_nsmul, two_mul]
end SumsDifferences.MultiScale
