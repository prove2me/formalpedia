-- Prove2me | Theorems.hex_44.hex_c5.Thm_ascPochhammer_eval_shift
-- name    : ascPochhammer_eval_shift
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:00:10.090405+00:00
-- url     : https://prove2.me/theorems/44c50e7e-5f97-4412-a17b-605d28191d7a
-- title:
--   asc Pochhammer eval shift: asc Pochhammer eval shift
-- statement:
--   A division-free shift identity for ascending Pochhammer symbols.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Pochhammer/Identities.lean#L23-L27
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Pochhammer/Identities.lean#L23-L27

module
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Definitions.hex_f3.hex_77.Def_Pochhammer_Identities
set_option autoImplicit true
@[expose] public section
open Polynomial
public section
noncomputable section

theorem ascPochhammer_eval_shift {R : Type*} [CommSemiring R] (p : R) (n : ℕ) :
    p * (ascPochhammer R n).eval (p + 1) =
      (p + n) * (ascPochhammer R n).eval p := by sorry
