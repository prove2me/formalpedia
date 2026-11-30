-- Prove2me | solution 1 for ascPochhammer_eval_double
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T01:57:37.103618+00:00
-- url     : https://prove2.me/submissions/68135786-eddd-4214-889e-bd06a0b1dcf2

module
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Definitions.hex_f3.hex_77.Def_Pochhammer_Identities

set_option autoImplicit true
@[expose] public section
open Polynomial
public section
noncomputable section
theorem _root_.solution {R : Type*} [Field R] [CharZero R] (p : R) (n : ℕ) :
    (ascPochhammer R (2 * n)).eval (2 * p) =
      4 ^ n * (ascPochhammer R n).eval p * (ascPochhammer R n).eval (p + 1 / 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega,
      ascPochhammer_succ_eval, ascPochhammer_succ_eval, ih,
      ascPochhammer_succ_eval, ascPochhammer_succ_eval, pow_succ]
    push_cast
    ring
