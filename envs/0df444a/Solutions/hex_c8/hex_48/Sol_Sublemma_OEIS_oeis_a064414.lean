-- Prove2me | solution 1 for Sublemma.OEIS.oeis_a064414
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-17T12:31:02.74669+00:00
-- url     : https://prove2.me/submissions/d1851f6f-d031-4acd-a898-9458e294d8ba

import Mathlib
import Definitions.hex_1b.hex_b6.Def_Sublemma_Rem_oeis_a064414

set_option autoImplicit false

open Problem

-- Credit: @cjchaffin
open Problem

/-! The map `(p.1, p.2) ↦ (p.2, p.1 + p.2)` permutes `(ZMod j)²`. Each `x` starts a run of
`alpha (addOrderOf x)` iterates from `(0, x)` before the first coordinate is next `0`; these runs
are disjoint, have total length `∑ φ(d) α(d)`, and cover `(ZMod j)²` exactly when every orbit
meets the line `0 × ZMod j`, i.e. when `j` divides some term of every sequence. -/

namespace FibExcursion

variable {j : ℕ}

abbrev State (j : ℕ) := ZMod j × ZMod j

def step (j : ℕ) : Equiv.Perm (State j) where
  toFun p := (p.2, p.1 + p.2)
  invFun p := (p.2 - p.1, p.1)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp

theorem hit_iff (x : ZMod j) (n : ℕ) :
    ((step j ^ n) (0, x)).1 = 0 ↔ addOrderOf x ∣ Nat.fib n := by
  have : (step j ^ n) (0, x) = (Nat.fib n • x, Nat.fib (n+1) • x) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih]
      change (_, Nat.fib n • x + Nat.fib (n+1) • x) = _
      rw [Nat.fib_add_two, add_nsmul]
  rw [this]
  exact addOrderOf_dvd_iff_nsmul_eq_zero.symm

theorem alpha_spec [NeZero j] (x : ZMod j) :
    0 < alpha (addOrderOf x) ∧ ((step j ^ alpha (addOrderOf x)) (0, x)).1 = 0 := by
  have h : {n : ℕ | 0 < n ∧ addOrderOf x ∣ Nat.fib n}.Nonempty :=
    ⟨orderOf (step j), orderOf_pos _, (hit_iff x _).1 (by simp)⟩
  exact ⟨(Nat.sInf_mem h).1, (hit_iff x _).2 (Nat.sInf_mem h).2⟩

abbrev Segment (j : ℕ) := (x : ZMod j) × Fin (alpha (addOrderOf x))

def place : Segment j → State j
  | ⟨x, i⟩ => (step j ^ i.val) (0, x)

theorem place_inj : Function.Injective (@place j) := by
  rintro ⟨x, i, hi⟩ ⟨y, k, hk⟩ h
  wlog hik : i ≤ k generalizing x y i k
  · exact (this y k hk x i hi h.symm (by omega)).symm
  have e : (0, x) = (step j ^ (k-i)) (0, y) := (step j ^ i).injective (by
    rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le hik]; exact h)
  obtain h0 | h0 := (k-i).eq_zero_or_pos
  · obtain rfl : i = k := by omega
    obtain rfl : x = y := by simpa [h0] using e
    rfl
  · have : alpha (addOrderOf y) ≤ k-i := Nat.sInf_le ⟨h0, (hit_iff y _).1 (by rw [← e])⟩
    omega

theorem line_covered [NeZero j] (n : ℕ) (x : ZMod j) :
    ∃ q : Segment j, place q = (step j ^ n) (0, x) := by
  induction n using Nat.strong_induction_on generalizing x with
  | h n ih =>
    by_cases hn : n < alpha (addOrderOf x)
    · exact ⟨⟨x, n, hn⟩, rfl⟩
    have hs := alpha_spec x
    have e : (step j ^ alpha (addOrderOf x)) (0, x) = (0, ((step j ^ alpha (addOrderOf x)) (0, x)).2) :=
      Prod.ext hs.2 rfl
    obtain ⟨q, hq⟩ := ih _ (Nat.sub_lt (by omega) hs.1) ((step j ^ alpha (addOrderOf x)) (0, x)).2
    refine ⟨q, hq.trans ?_⟩
    rw [← e, ← Equiv.Perm.mul_apply, ← pow_add, Nat.sub_add_cancel (by omega)]

theorem G_iter (a b k : ℕ) :
    (step j ^ k) ((a : ZMod j), (b : ZMod j)) = ((G a b k : ZMod j), (G a b (k+1) : ZMod j)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih]
    change (_, (G a b k : ZMod j) + (G a b (k+1) : ZMod j)) = _
    simp [G]

theorem segment_card [NeZero j] :
    Fintype.card (Segment j) = ∑ d ∈ j.divisors, Nat.totient d * alpha d := by
  rw [Fintype.card_sigma, ← Finset.sum_fiberwise_of_maps_to (g := addOrderOf) (t := j.divisors)
    fun x _ => Nat.mem_divisors.2 ⟨by simpa using addOrderOf_dvd_card (x := x), NeZero.ne j⟩]
  refine Finset.sum_congr rfl fun d h => ?_
  rw [Finset.sum_const_nat (m := alpha d) fun x hx => by simp [(Finset.mem_filter.1 hx).2],
    IsAddCyclic.card_addOrderOf_eq_totient (by simpa using (Nat.mem_divisors.1 h).1)]

end FibExcursion

open FibExcursion in
theorem solution : ∀ j : ℕ, 0 < j →
    ((∀ a b : ℕ, 0 < a → 0 < b → ∃ k, j ∣ G a b k) ↔
      j ^ 2 = ∑ d ∈ j.divisors, Nat.totient d * alpha d) := by
  intro j hj
  have : NeZero j := ⟨hj.ne'⟩
  have hc : Fintype.card (State j) = j^2 := by simp [sq]
  rw [← hc, ← segment_card, eq_comm, ← (Fintype.bijective_iff_injective_and_card place).trans
    (and_iff_right place_inj), Function.Bijective, and_iff_right place_inj]
  constructor
  · intro h p
    obtain ⟨k, hk⟩ := h (p.1.val+j) (p.2.val+j) (by omega) (by omega)
    have e : (step j ^ k) p = (0, ((step j ^ k) p).2) := Prod.ext (by
      simpa using (congrArg Prod.fst (G_iter (j := j) (p.1.val+j) (p.2.val+j) k)).trans
        ((ZMod.natCast_eq_zero_iff _ _).2 hk)) rfl
    obtain ⟨q, hq⟩ := line_covered ((orderOf (step j) - 1) * k) ((step j ^ k) p).2
    refine ⟨q, hq.trans ?_⟩
    rw [← e, ← Equiv.Perm.mul_apply, ← pow_add, ← add_one_mul,
      Nat.sub_one_add_one (orderOf_pos (step j)).ne', pow_mul, pow_orderOf_eq_one, one_pow]
    rfl
  · intro hs a b _ _
    obtain ⟨⟨x, k, hk⟩, e⟩ := hs (a, b)
    have := congrArg Prod.fst (G_iter (j := j) a b (alpha (addOrderOf x) - k))
    rw [← e, place, ← Equiv.Perm.mul_apply, ← pow_add, Nat.sub_add_cancel hk.le,
      (alpha_spec x).2] at this
    exact ⟨_, (ZMod.natCast_eq_zero_iff _ _).1 this.symm⟩
