-- Prove2me | Theorems.hex_38.hex_80.Thm_ascPochhammer_smeval_add
-- name    : ascPochhammer_smeval_add
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:11:45.474871+00:00
-- url     : https://prove2.me/theorems/38800bdf-42ef-5da8-a17e-8c16081e0b8e
-- title:
--   asc Pochhammer smeval add: asc Pochhammer smeval add
-- statement:
--   Smeval form of `ascPochhammer_eval_add`, matching the statement shape of
--   `Ring.descPochhammer_smeval_add`.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Pochhammer/Vandermonde.lean#L60-L65
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Pochhammer/Vandermonde.lean#L60-L65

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

theorem ascPochhammer_smeval_add [CommSemiring R] (r s : R) (k : ℕ) :
    (ascPochhammer ℕ k).smeval (r + s) =
      ∑ ij ∈ antidiagonal k,
        (k.choose ij.1 : R) *
          ((ascPochhammer ℕ ij.1).smeval r * (ascPochhammer ℕ ij.2).smeval s) := by sorry
