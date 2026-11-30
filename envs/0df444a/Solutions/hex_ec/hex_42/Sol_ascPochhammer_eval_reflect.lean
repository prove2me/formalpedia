-- Prove2me | solution 1 for ascPochhammer_eval_reflect
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:04:15.048291+00:00
-- url     : https://prove2.me/submissions/d2e5e738-e72e-43f9-81bf-1139a2e3e6dd

module
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Definitions.hex_f3.hex_77.Def_Pochhammer_Identities
public import Theorems.hex_3d.hex_ff.Thm_ascPochhammer_eval_split_reflect

set_option autoImplicit true
@[expose] public section
open Polynomial
public section
noncomputable section
theorem _root_.solution {R : Type*} [CommRing R] (p : R) (n : ℕ) :
    (ascPochhammer R n).eval (1 - p - n) =
      (-1 : R) ^ n * (ascPochhammer R n).eval p := by
  have H := ascPochhammer_eval_split_reflect p (m := 0) (n := n) (Nat.zero_le n)
  simp only [Nat.sub_zero, ascPochhammer_zero, Polynomial.eval_one, mul_one] at H
  rw [H, ← mul_assoc, ← mul_pow]
  simp
