-- Prove2me | solution 1 for PvsNP.normalized_fingerprint_sum
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-11-28T03:04:56.660058+00:00
-- url     : https://prove2.me/submissions/2bc71c7c-d6cd-49c3-a37b-a686028d961e

import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.ZMod.Basic

set_option autoImplicit false

open scoped BigOperators

theorem solution {FieldValue Index Slot : Type}
    [Field FieldValue] [Algebra (ZMod 2) FieldValue] [Fintype Index] [Fintype Slot]
    (base : FieldValue) (nonzero : base ≠ 0)
    (basis : Module.Basis Slot (ZMod 2) FieldValue)
    (offset : Slot → ℕ) (powers : ∀ i, basis i = base ^ offset i)
    (start : Index → ℕ) (value : Index → FieldValue) :
    (∑ x, ∑ i,
      (algebraMap (ZMod 2) FieldValue)
        (basis.repr ((base ^ start x)⁻¹ * value x) i) * base ^ (start x + offset i)) =
      ∑ x, value x := by
  apply Finset.sum_congr rfl
  intro x _
  let word := (base ^ start x)⁻¹ * value x
  have decoded : (∑ i, (algebraMap (ZMod 2) FieldValue) (basis.repr word i) *
      base ^ offset i) = word := by
    simpa only [Algebra.smul_def, powers] using basis.sum_repr word
  change (∑ i, (algebraMap (ZMod 2) FieldValue) (basis.repr word i) *
    base ^ (start x + offset i)) = value x
  calc
    _ = base ^ start x * ∑ i, (algebraMap (ZMod 2) FieldValue) (basis.repr word i) *
        base ^ offset i := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [pow_add]
      ac_rfl
    _ = value x := by
      rw [decoded]
      exact mul_inv_cancel_left₀ (pow_ne_zero _ nonzero) _

#print axioms solution
