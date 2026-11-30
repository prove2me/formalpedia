-- Prove2me | solution 1 for ThreeSumFuture.pooled_partition_moment
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-29T01:02:47.381908+00:00
-- url     : https://prove2.me/submissions/6286f5aa-ec4e-4ff6-8d73-f737f759eed7

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

public section
open scoped BigOperators

theorem solution {Q : Type} [Fintype Q] (size weight : Q → ℕ) (cap k : ℕ)
    (hcap : 0 < cap) (hk : 0 < k) :
    ∃ label : ∀ q : Q, Fin (size q) → Fin (size q / cap + 1),
      (∀ q j, (Finset.univ.filter (fun i => label q i = j)).card ≤ cap) ∧
      (∑ q, ∑ j, (Finset.univ.filter (fun i => label q i = j)).card ^ k) ≤
        cap ^ (k - 1) * ∑ q, size q ∧
      cap * (∑ q, (size q / cap + 1) * weight q) ≤
        cap * (∑ q, weight q) + ∑ q, size q * weight q := by
  classical
  let label (q : Q) (i : Fin (size q)) : Fin (size q / cap + 1) :=
    ⟨i.val / cap, Nat.lt_succ_of_le (Nat.div_le_div_right i.isLt.le)⟩
  let fiber (q : Q) (j : Fin (size q / cap + 1)) := Finset.univ.filter fun i => label q i = j
  have hbucket (q : Q) (j : Fin (size q / cap + 1)) : (fiber q j).card ≤ cap := by
    let rem : ↥(fiber q j) → Fin cap := fun i => ⟨i.val.val % cap, Nat.mod_lt _ hcap⟩
    have hinj : Function.Injective rem := by
      intro i i' heq
      have hi : i.val.val / cap = j.val := congrArg Fin.val (Finset.mem_filter.mp i.property).2
      have hi' : i'.val.val / cap = j.val := congrArg Fin.val (Finset.mem_filter.mp i'.property).2
      have hr : i.val.val % cap = i'.val.val % cap := congrArg Fin.val heq
      apply Subtype.ext
      apply Fin.ext
      calc
        i.val.val = i.val.val % cap + cap * (i.val.val / cap) := (Nat.mod_add_div _ _).symm
        _ = i'.val.val % cap + cap * (i'.val.val / cap) := by rw [hr,hi,hi']
        _ = i'.val.val := Nat.mod_add_div _ _
    simpa using Fintype.card_le_of_injective rem hinj
  have hsum (q : Q) : (∑ j, (fiber q j).card) = size q := by
    calc
      _ = ∑ j : Fin (size q / cap + 1), ∑ i : Fin (size q),
          if label q i = j then (1 : ℕ) else 0 := by
        simp only [fiber, Finset.card_eq_sum_ones, Finset.sum_filter]
      _ = ∑ i : Fin (size q), ∑ j : Fin (size q / cap + 1),
          if label q i = j then (1 : ℕ) else 0 := Finset.sum_comm
      _ = _ := by simp
  refine ⟨label, hbucket, ?_, ?_⟩
  · change (∑ q, ∑ j, (fiber q j).card ^ k) ≤ cap^(k-1) * ∑ q, size q
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro q _
    calc
      _ ≤ ∑ j, cap^(k-1) * (fiber q j).card := by
        apply Finset.sum_le_sum
        intro j _
        calc
          (fiber q j).card ^ k = (fiber q j).card ^ (k-1) * (fiber q j).card := by
            rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ k)]
          _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (hbucket q j) (k-1))
      _ = _ := by rw [← Finset.mul_sum, hsum]
  · calc
      cap * (∑ q, (size q / cap + 1) * weight q) =
          ∑ q, cap * ((size q / cap + 1) * weight q) := Finset.mul_sum ..
      _ ≤ ∑ q, (cap * weight q + size q * weight q) := by
        apply Finset.sum_le_sum
        intro q _
        have hsize : cap * (size q / cap) ≤ size q := by
          simpa only [mul_comm] using Nat.div_mul_le_self (size q) cap
        calc
          _ = cap * weight q + (cap * (size q / cap)) * weight q := by
            simp [Nat.mul_add, Nat.add_mul, mul_assoc, add_comm]
          _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_right _ hsize) _
      _ = _ := by rw [Finset.sum_add_distrib, Finset.mul_sum]
