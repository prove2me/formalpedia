-- Prove2me | Theorems.hex_3b.hex_eb.Thm_ascPochhammer_eval_add_sum_range
-- name    : ascPochhammer_eval_add_sum_range
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:11:49.843627+00:00
-- url     : https://prove2.me/theorems/3beb3f67-7d35-4fae-9acb-073053783f4a
-- title:
--   asc Pochhammer eval add sum range: asc Pochhammer eval add sum range
-- statement:
--   Range form of `ascPochhammer_eval_add`.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Pochhammer/Vandermonde.lean#L68-L73
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Pochhammer/Vandermonde.lean#L68-L73

module
public import Mathlib.Algebra.Order.Antidiag.Pi
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.RingTheory.Binomial
public import Definitions.hex_8b.hex_fe.Def_Pochhammer_Vandermonde
set_option autoImplicit true
@[expose] public section
open Finset Polynomial
public section
noncomputable section
variable {R : Type*}

theorem ascPochhammer_eval_add_sum_range [CommSemiring R] (r s : R) (k : ℕ) :
    (ascPochhammer R k).eval (r + s) =
      ∑ m ∈ range (k + 1),
        (k.choose m : R) *
          ((ascPochhammer R m).eval r * (ascPochhammer R (k - m)).eval s) := by sorry
