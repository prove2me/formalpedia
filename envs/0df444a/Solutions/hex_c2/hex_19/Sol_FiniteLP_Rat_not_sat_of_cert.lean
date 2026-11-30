-- Prove2me | solution 1 for FiniteLP.Rat.not_sat_of_cert
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T23:42:14.540848+00:00
-- url     : https://prove2.me/submissions/4b60466d-fcfe-44a0-a573-91da11295324

module
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Rat.Defs
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.Lift
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Set
public import Mathlib.Algebra.Order.Field.Rat
public import Definitions.hex_90.hex_36.Def_ErdosPaperI_RationalFarkas

set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators
open FiniteLP FiniteLP.Rat
universe u v
variable {J : Type u} {N : Type v}
namespace FiniteLP.Rat
theorem _root_.solution [Fintype J] [Fintype N] {M : J → N → ℚ} {b : J → ℚ}
    {x : N → ℚ} {y : J → ℚ} (hx : Sat M b x) (hy : Cert M b y) : False := by
  obtain ⟨hy0, hyM, hyb⟩ := hy
  have h1 : ∑ j, y j * (∑ k, M j k * x k) ≤ ∑ j, y j * b j :=
    Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hx j) (hy0 j)
  have h2 : ∑ j, y j * (∑ k, M j k * x k) = ∑ k, (∑ j, y j * M j k) * x k := by
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring
  rw [h2] at h1
  have h3 : ∑ k, (∑ j, y j * M j k) * x k = 0 := by
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [hyM k, zero_mul]
  rw [h3] at h1
  linarith
end FiniteLP.Rat
