-- Prove2me | solution 1 for PrimeGap186.trial_rounded_row_mass
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T15:58:31.923518+00:00
-- url     : https://prove2.me/submissions/64d47261-0eaa-44d0-809f-76cd3b193134

import Mathlib
import Definitions.hex_96.hex_42.Def_PrimeGaps186Defs
open MeasureTheory Set PrimeGap186
private lemma triangle186 (N : ℕ) (a b : ℕ → ℕ) :
    (∑ r ∈ Finset.range N, ∑ i ∈ Finset.range (r+1), a i * b (r-i)) ≤
      (∑ i ∈ Finset.range N, a i) * (∑ j ∈ Finset.range N, b j) := by
  let R := Finset.range N
  have row (r : ℕ) (hr : r ∈ R) :
      (∑ i ∈ Finset.range (r+1), a i * b (r-i)) =
      ∑ i ∈ R, if i ≤ r then a i * b (r-i) else 0 := by
    rw [←Finset.sum_filter]
    have he : R.filter (fun i => i ≤ r) = Finset.range (r+1) := by
      unfold R at hr ⊢
      ext i
      simp only [Finset.mem_filter,Finset.mem_range] at hr ⊢
      omega
    rw [he]
  rw [Finset.sum_congr (s₁ := R) rfl row,Finset.sum_comm,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rw [←Finset.sum_filter,←Finset.mul_sum]
  apply Nat.mul_le_mul_left
  let T := R.filter (fun r => i ≤ r)
  have hinj : Set.InjOn (fun r : ℕ => r-i) ↑T := by
    intro r hr s hs he
    have := (Finset.mem_filter.mp hr).2
    have := (Finset.mem_filter.mp hs).2
    dsimp at he
    omega
  rw [←Finset.sum_image (f := b) hinj]
  apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun j _ _ => Nat.zero_le _)
  intro j hj
  obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hj
  have := Finset.mem_range.mp (Finset.mem_filter.mp hr).1
  exact Finset.mem_range.mpr (by omega)

theorem solution (N S : ℕ) (hs : 0 < S) (L : List (ℕ × ℕ × ℕ))
    (A : ℕ → ℕ → ℕ) (y : ℕ → ℕ) :
    let mass := fun k => ∑ i ∈ Finset.range N, A k i
    let B := (L.map (fun e => e.2.2 * mass e.1 * mass e.2.1)).sum
    let z := fun r => (L.map (fun e => e.2.2 *
      ∑ i ∈ Finset.range (r+1), A e.1 i * A e.2.1 (r-i))).sum
    (∀ r < N, y r ≤ (z r + S - 1)/S) →
    (∑ r ∈ Finset.range N, y r) ≤ B/S + N := by
  intro mass B z h
  have total : (∑ r ∈ Finset.range N, z r) ≤ B := by
    unfold B z
    clear h
    induction L with
    | nil => simp
    | cons e l ih =>
      simp only [List.map_cons,List.sum_cons,Finset.sum_add_distrib,←Finset.mul_sum]
      apply Nat.add_le_add _ ih
      rw [mul_assoc]
      exact Nat.mul_le_mul_left _ (triangle186 N (A e.1) (A e.2.1))
  have bound : (∑ r ∈ Finset.range N, y r) * S ≤ B + N*S := by
    rw [Finset.sum_mul]
    have le (r : ℕ) (hr : r ∈ Finset.range N) : y r * S ≤ z r + S := by
      exact (Nat.mul_le_mul_right S (h r (Finset.mem_range.mp hr))).trans
        ((Nat.div_mul_le_self _ _).trans (Nat.sub_le _ _))
    apply le_trans (Finset.sum_le_sum le)
    rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,smul_eq_mul]
    exact Nat.add_le_add_right total _
  have := Nat.div_le_div_right (c := S) bound
  rw [Nat.mul_div_cancel _ hs,mul_comm N S,Nat.add_mul_div_left _ _ hs] at this
  exact this
