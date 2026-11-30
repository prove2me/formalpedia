-- Prove2me | solution 1 for FoundationsML.MultiClass.bagging_noisy_coordinates_example
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T19:41:48.628129+00:00
-- url     : https://prove2.me/submissions/784bbf18-d0f4-4835-b046-ed6e443f936b

import Mathlib

set_option maxRecDepth 100000 in
open Finset in
theorem solution :
    let p : Bool → (Fin 7 → Bool) → ℝ := fun y x =>
      (1 / 2) * ∏ i, (if x i = y then (9 / 10 : ℝ) else 1 / 10)
    let PE : ((Fin 7 → Bool) → Bool) → ℝ := fun C => ∑ y, ∑ x, if C x ≠ y then p y x else 0
    let maj : (Fin 7 → Bool) → Bool := fun x => decide (4 ≤ (univ.filter fun i => x i = true).card)
    (∑ y, ∑ x, p y x = 1) ∧
    (∀ C : (Fin 7 → Bool) → Bool, PE maj ≤ PE C) ∧
    PE maj = 341 / 125000 ∧
    (∀ i : Fin 7, PE (fun x => x i) = 1 / 10) ∧
    (∀ (ι : Type) [Fintype ι] (w : ι → ℝ) (A : ι → Fin 7), ∑ s, w s = 1 →
      (∑ s, w s * PE (fun x => x (A s))) - PE maj = 12159 / 125000) := by
  intro p PE maj
  set q : Bool → (Fin 7 → Bool) → ℕ := fun y x => ∏ i, (if x i = y then 9 else 1) with hq
  have hp : ∀ y x, p y x = (q y x : ℝ) / (2 * 10 ^ 7) := by
    intro y x
    simp only [p, hq, Nat.cast_prod]
    have : ∀ i, (if x i = y then (9 / 10 : ℝ) else 1 / 10) =
        ((if x i = y then 9 else 1 : ℕ) : ℝ) / 10 := by
      intro i; split_ifs <;> norm_num
    rw [prod_congr rfl fun i _ => this i, prod_div_distrib, prod_const, card_univ, Fintype.card_fin]
    ring
  -- PE as a sum over x
  have hPE : ∀ C, PE C = ((∑ x, q (!C x) x : ℕ) : ℝ) / (2 * 10 ^ 7) := by
    intro C
    simp only [PE]
    rw [sum_comm, Nat.cast_sum, sum_div]
    refine sum_congr rfl fun x _ => ?_
    rw [Fintype.sum_bool]
    cases hC : C x <;> simp [hp]
  have htot : (∑ y, ∑ x, q y x) = 2 * 10 ^ 7 := by
    have : (∑ y : Bool, ∑ x : Fin 7 → Bool, ∏ i, (if x i = y then 9 else 1 : ℕ)) = 2 * 10 ^ 7 := by
      decide
    exact this
  have hmaj : (∑ x, q (!maj x) x) = 54560 := by
    have : (∑ x : Fin 7 → Bool, ∏ i, (if x i = !decide (4 ≤ (univ.filter fun i => x i = true).card)
        then 9 else 1 : ℕ)) = 54560 := by decide
    exact this
  have hcoord : ∀ i : Fin 7, (∑ x, q (!x i) x) = 2 * 10 ^ 6 := by
    have : ∀ i : Fin 7, (∑ x : Fin 7 → Bool, ∏ j, (if x j = !x i then 9 else 1 : ℕ)) = 2 * 10 ^ 6 := by
      decide
    exact this
  have hbayes : ∀ x, ∀ b : Bool, q (!maj x) x ≤ q b x := by
    have : ∀ (x : Fin 7 → Bool) (b : Bool),
        (∏ i, (if x i = !decide (4 ≤ (univ.filter fun i => x i = true).card) then 9 else 1 : ℕ)) ≤
          ∏ i, (if x i = b then 9 else 1 : ℕ) := by decide
    exact this
  have hPEmaj : PE maj = 341 / 125000 := by rw [hPE, hmaj]; norm_num
  have hPEc : ∀ i : Fin 7, PE (fun x => x i) = 1 / 10 := by
    intro i; rw [hPE, hcoord i]; norm_num
  refine ⟨?_, ?_, hPEmaj, hPEc, ?_⟩
  · simp only [hp]
    simp_rw [← sum_div]
    rw [show (∑ y, ∑ x, (q y x : ℝ)) = ((∑ y, ∑ x, q y x : ℕ) : ℝ) by push_cast; rfl, htot]
    norm_num
  · intro C
    rw [hPE, hPE]
    gcongr
    exact hbayes _ _
  · intro ι _ w A hw
    simp only [hPEc, hPEmaj]
    rw [← sum_mul, hw]
    norm_num
