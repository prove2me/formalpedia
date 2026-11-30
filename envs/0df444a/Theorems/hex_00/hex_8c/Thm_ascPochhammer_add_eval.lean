-- Prove2me | Theorems.hex_00.hex_8c.Thm_ascPochhammer_add_eval
-- name    : ascPochhammer_add_eval
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:57:20.117351+00:00
-- url     : https://prove2.me/theorems/008c0aa6-970c-4e96-87cd-36b837c044f7
-- title:
--   asc Pochhammer add eval: asc Pochhammer add eval
-- statement:
--   Evaluation of the product formula for ascending Pochhammer symbols.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Pochhammer/Identities.lean#L30-L33
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Pochhammer/Identities.lean#L30-L33

module
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Definitions.hex_f3.hex_77.Def_Pochhammer_Identities
set_option autoImplicit true
@[expose] public section
open Polynomial
public section
noncomputable section

theorem ascPochhammer_add_eval {R : Type*} [CommSemiring R] (p : R) (n m : ℕ) :
    (ascPochhammer R (n + m)).eval p =
      (ascPochhammer R n).eval p * (ascPochhammer R m).eval (p + n) := by sorry
