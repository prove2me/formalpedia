-- Prove2me | solution 1 for ascPochhammerTransform_X_mul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:39:24.914341+00:00
-- url     : https://prove2.me/submissions/bfd8d6bf-ed82-432e-aa25-a019a0584616

module
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.Algebra.Polynomial.Degree.Support
public import Mathlib.Algebra.Polynomial.Eval.SMul
public import Definitions.hex_e4.hex_32.Def_Pochhammer_PochhammerTransform

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
variable (R : Type*) [CommRing R]
theorem _root_.solution (p : Polynomial R) :
    ascPochhammerTransform R (Polynomial.X * p) =
      Polynomial.X *
        (ascPochhammerTransform R p).comp (Polynomial.X + 1) := by
  refine Polynomial.induction_on' p ?_ ?_
  · intro p q hp hq
    simp [mul_add, hp, hq]
  · intro n a
    rw [Polynomial.X_mul_monomial]
    rw [ascPochhammerTransform_monomial]
    rw [ascPochhammerTransform_monomial]
    rw [ascPochhammer_succ_left]
    rw [Polynomial.smul_comp]
    rw [mul_smul_comm]
