-- Prove2me | solution 1 for IsCyclic.card_filter_dvd_orderOf_eq_mul_prod_primeFactors
-- status  : ACCEPTED   (prove)
-- author  : @riccardo.brasca
-- created : 2026-09-29T21:35:20.827535+00:00
-- url     : https://prove2.me/submissions/6adab0e8-b494-4254-b9f7-950c38e14f0e

/- Transplanted from https://github.com/TauCetiProject/TauCeti at 948fe4751b1fe528b6d580c522ca5d743d47f185.
Original source copyright/license notices are retained below.
Generated exclusively from compiler declaration, command, and reference facts. -/
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Theorems.hex_41.hex_c0.Thm_IsCyclic_card_filter_dvd_orderOf_mul_prod_primeFactors

section
set_option autoImplicit true
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/-!
# Counting the elements of a cyclic group by a condition on their order

In a finite cyclic group, the number of elements whose order satisfies a predicate `p` is the sum
of `φ d` over the divisors `d` of the group order that satisfy `p`.

Mathlib counts elements of an *exact* order: `IsCyclic.card_orderOf_eq_totient` says there are
`φ d` of them for each `d` dividing the group order. Summing that over the divisors selected by
`p` is the whole content here.

The point of stating it for a predicate is that it turns a count defined by a condition on orders
into an arithmetic sum over divisors, where the group has disappeared. Whatever `p` is, the answer
is a totient sum over `{d ∣ #α | p d}`, so it can then be evaluated or estimated by number theory
alone.

## Main results

* `IsCyclic.card_filter_orderOf_eq_sum_totient`, and its additive counterpart: the count of
  elements whose order satisfies `p` is `∑ φ d` over the divisors `d` of the group order with
  `p d`.
* `IsCyclic.card_filter_dvd_orderOf_eq_sum_totient`: the case `p = (f ∣ ·)`.
* `IsCyclic.card_filter_dvd_orderOf_mul_prod_primeFactors`, and its additive counterpart: that
  case in closed form, in `ℕ`.
* `IsCyclic.card_filter_dvd_orderOf_eq_mul_prod_primeFactors`, and its additive counterpart: the
  closed form as a product over `ℚ`.
* `IsCyclic.le_card_filter_dvd_orderOf`, and its additive counterpart: the uniform lower bound
  `(1 - 2 ^ -r) ^ #f.primeFactors` for the proportion of elements of order divisible by `f`, when
  `f ^ r ∣ #α`.

## The elements of order divisible by `f`, in closed form

Let `α` have order `h` and let `f` divide `h`. The elements of `α` whose order is a multiple of
`f` are counted exactly:

`#{τ | f ∣ orderOf τ} = h * ∏ p ∣ f, (1 - p ^ -(v_p h - v_p f + 1))`,

the product running over the primes of `f`. Writing `τ = g ^ k` for a generator `g`, `f` divides
the order of `τ` exactly when `p ^ (v_p h - v_p f + 1)` fails to divide `k` for every prime `p` of
`f` (`IsOfFinOrder.dvd_orderOf_pow_iff`). Those conditions constrain `k` modulo coprime prime
powers, so they are independent and the count is a product.

Two forms of the count are recorded: an identity in `ℕ`, cleared of denominators, and the
displayed product over `ℚ`. At `f = h` every exponent is `1` and the count becomes Euler's
product formula `Nat.totient_mul_prod_primeFactors`, since the elements whose order is a multiple
of `h` are the `φ h` generators.

The third result is the estimate that makes the count usable when `f` is fixed and `h` is
divisible by a high power of `f`: if `f ^ r ∣ h` with `1 ≤ r`, every factor of the product is at
least `1 - 2 ^ -r`, so the proportion of elements of order divisible by `f` is at least
`(1 - 2 ^ -r) ^ #f.primeFactors`, which tends to `1` as `r` grows.
-/

 section

open Finset Nat

open scoped Function -- for the `on` notation in `Pairwise (Nat.Coprime on a)`

variable {α : Type*} [Group α] [Fintype α] [IsCyclic α]





namespace IsCyclic
end IsCyclic
section IsCyclic
open IsCyclic

variable {f : ℕ}





/-- **Euler's product formula for the elements of order divisible by `f`.** For `f` dividing the
order `h` of a cyclic group, the elements of order divisible by `f` are a proportion
`∏ p ∣ f, (1 - p ^ -(v_p h - v_p f + 1))` of the group, the product running over the primes of
`f`. -/

theorem solution (hf : f ∣ _root_.Fintype.card α) :
    (#{τ : α | f ∣ _root_.orderOf τ} : ℚ) = _root_.Fintype.card α *
      ∏ p ∈ f.primeFactors,
        (1 - ((p : ℚ) ^ ((_root_.Fintype.card α).factorization p - f.factorization p + 1))⁻¹) := by
  obtain ⟨e, he⟩ : ∃ e : ℕ → ℕ,
      ∀ p, e p = (_root_.Fintype.card α).factorization p - f.factorization p + 1 := ⟨_, fun _ => _root_.rfl⟩
  have hkey := _root_.IsCyclic.card_filter_dvd_orderOf_mul_prod_primeFactors (α := α) hf
  simp only [← he] at hkey ⊢
  have hne : ∀ p ∈ f.primeFactors, ((p : ℚ) ^ e p) ≠ 0 := fun p hp =>
    _root_.pow_ne_zero _ (Nat.cast_ne_zero.mpr (_root_.Nat.prime_of_mem_primeFactors hp).ne_zero)
  have hDne : (∏ p ∈ f.primeFactors, ((p : ℚ) ^ e p)) ≠ 0 := Finset.prod_ne_zero_iff.mpr hne
  have hsub : ((∏ p ∈ f.primeFactors, (p ^ e p - 1) : ℕ) : ℚ)
      = ∏ p ∈ f.primeFactors, ((p : ℚ) ^ e p - 1) := by
    rw [_root_.Nat.cast_prod]
    refine _root_.Finset.prod_congr _root_.rfl fun p hp => ?_
    rw [_root_.Nat.cast_sub (_root_.Nat.one_le_pow _ _ (_root_.Nat.pos_of_mem_primeFactors hp))]
    push_cast
    ring
  have hfactor : ∏ p ∈ f.primeFactors, ((p : ℚ) ^ e p - 1)
      = (∏ p ∈ f.primeFactors, (1 - ((p : ℚ) ^ e p)⁻¹)) *
          ∏ p ∈ f.primeFactors, ((p : ℚ) ^ e p) := by
    rw [← _root_.Finset.prod_mul_distrib]
    exact _root_.Finset.prod_congr _root_.rfl fun p hp => by
      rw [_root_.sub_mul, _root_.one_mul, _root_.inv_mul_cancel₀ (hne p hp)]
  refine _root_.mul_right_cancel₀ hDne ?_
  calc (#{τ : α | f ∣ _root_.orderOf τ} : ℚ) * ∏ p ∈ f.primeFactors, ((p : ℚ) ^ e p)
      = ((#{τ : α | f ∣ _root_.orderOf τ} * ∏ p ∈ f.primeFactors, p ^ e p : ℕ) : ℚ) := by push_cast; ring
    _ = ((_root_.Fintype.card α * ∏ p ∈ f.primeFactors, (p ^ e p - 1) : ℕ) : ℚ) := by rw [hkey]
    _ = (_root_.Fintype.card α : ℚ) * ∏ p ∈ f.primeFactors, ((p : ℚ) ^ e p - 1) := by
        rw [_root_.Nat.cast_mul, hsub]
    _ = (_root_.Fintype.card α : ℚ) * (∏ p ∈ f.primeFactors, (1 - ((p : ℚ) ^ e p)⁻¹)) *
          ∏ p ∈ f.primeFactors, ((p : ℚ) ^ e p) := by rw [hfactor]; ring



end IsCyclic

end
end
