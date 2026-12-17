-- Prove2me | solution 1 for Sublemma.OEIS.oeis_a212837
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-17T12:33:11.341408+00:00
-- url     : https://prove2.me/submissions/e13cfb5a-908b-4f56-b267-62b024432085

import Mathlib
import Definitions.hex_74.hex_0c.Def_Sublemma_Rem_oeis_a212837

set_option autoImplicit false

open Problem
open PowerSeries Finset

/-!
# OEIS A212837

Source: https://oeis.org/A212837 (OEIS Foundation, CC BY-SA 4.0).
R. H. Hardin contributed the sequence and Colin Barker conjectured the
generating function and recurrence. The registered formalization was submitted
by @jleguina. Proof credit: @grp06.
-/

namespace Problem

open Finset PowerSeries
open scoped BigOperators

-- The tags 0, 1, and 2 denote the low endpoint, high endpoint, and interior.
private def tag (n : ℕ) (x : Fin (n + 1)) : Fin 3 :=
  if x.val = 0 then 0 else if x.val = n then 1 else 2

private theorem tag_low {n} (x : Fin (n + 1)) : tag n x = 0 ↔ x.val = 0 := by
  unfold tag
  split_ifs <;> simp_all +decide

private theorem tag_high {n} (hn : 0 < n) (x : Fin (n + 1)) :
    tag n x = 1 ↔ x.val = n := by
  unfold tag
  split_ifs <;> simp_all +decide
  omega

private theorem tag_interior {n} (x : Fin (n + 1)) :
    tag n x = 2 ↔ x.val ≠ 0 ∧ x.val ≠ n := by
  unfold tag
  split_ifs <;> simp_all +decide

private def letters (n : ℕ) (c : Fin 3) := univ.filter fun x => tag n x = c

private theorem card_letters {n} (hn : 0 < n) (c : Fin 3) :
    (letters n c).card = if c = 2 then n - 1 else 1 := by
  have h : Fin.last n ≠ 0 := by
    intro e
    exact (Nat.ne_of_gt hn) (congrArg Fin.val e)
  have low : letters n 0 = {0} := by
    ext x
    simp [letters, tag_low]
  have high : letters n 1 = {Fin.last n} := by
    ext x
    simp [letters, tag_high hn, Fin.ext_iff]
  have middle : letters n 2 = (univ.erase 0).erase (Fin.last n) := by
    ext x
    have last : x.val = n ↔ x = Fin.last n := by
      constructor
      · intro e
        exact Fin.ext e
      · rintro rfl
        rfl
    simp [letters, tag_interior, last, and_comm]
  fin_cases c
  · simpa +decide using congrArg card low
  · simpa +decide using congrArg card high
  · simp +decide [middle, card_erase_of_mem, h]

private abbrev validWords (m : ℕ) : Finset (Fin m → Fin 3) :=
  univ.filter fun w => ∀ i j : Fin m, j.val = i.val + 1 →
    ¬ ((w i = 0 ∧ w j = 1) ∨ (w i = 1 ∧ w j = 0))

private abbrev slots {m : ℕ} (w : Fin m → Fin 3) := univ.filter fun i => w i = 2

private theorem card_words (n : ℕ) (hn : 0 < n) :
    a n = ∑ w ∈ validWords 4, (n - 1) ^ (slots w).card := by
  let label (f : Fin 4 → Fin (n + 1)) (i) := tag n (f i)
  have eq : (univ.filter fun f => label f ∈ validWords 4).card = a n := by
    unfold a
    congr 1
    ext f
    simp [validWords, label, tag_low, tag_high hn, zn]
  rw [← eq, ← sum_card_fiberwise_eq_card_filter univ (validWords 4) label]
  apply sum_congr rfl
  intro w _
  have fiber : (univ.filter fun f => label f = w) = Fintype.piFinset (fun i => letters n (w i)) := by
    ext f
    simp [letters, funext_iff, label]
  rw [fiber, Fintype.card_piFinset]
  simp_rw [card_letters hn]
  rw [prod_ite, prod_const_one, mul_one, prod_const]

private def interiorNumber {m : ℕ} (w : Fin m → Fin 3) : Fin (m + 1) :=
  ⟨(slots w).card, by
    have h := Finset.card_le_univ (slots w)
    simpa only [Fintype.card_fin, Nat.lt_succ_iff] using h⟩

private def populations (j : Fin 5) : ℕ :=
  if j.val = 0 then 2 else if j.val = 1 then 12 else if j.val = 2 then 18
  else if j.val = 3 then 8 else 1

-- This finite calculation ranges over the 3^4 tag words only.
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem tag_populations : ∀ j : Fin 5,
    ((validWords 4).filter fun w => interiorNumber w = j).card = populations j := by
  intro j
  fin_cases j <;> decide

private theorem count_shifted (n : ℕ) (hn : 0 < n) :
    a n = 2 + 12 * (n - 1) + 18 * (n - 1) ^ 2 + 8 * (n - 1) ^ 3 + (n - 1) ^ 4 := by
  rw [card_words n hn]
  calc
    (∑ w ∈ validWords 4, (n - 1) ^ (slots w).card) =
        ∑ j : Fin 5, ∑ w ∈ (validWords 4).filter (fun w => interiorNumber w = j),
          (n - 1) ^ j.val := by
      symm
      exact Finset.sum_fiberwise_of_maps_to' (fun _ _ => mem_univ _)
        (fun j : Fin 5 => (n - 1) ^ j.val)
    _ = ∑ j : Fin 5, populations j * (n - 1) ^ j.val := by
      simp only [sum_const, Nat.nsmul_eq_mul, tag_populations]
    _ = _ := by
      norm_num [Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ, populations]
      ring

private def quartic {R : Type*} [Ring R] (x : R) : R :=
  x ^ 4 + 4 * x ^ 3 - 4 * x + 1

private theorem cast_count {R : Type*} [CommRing R] (n : ℕ) (hn : 0 < n) :
    (a n : R) = quartic (n : R) := by
  have h := congrArg (fun k : ℕ => (k : R)) (count_shifted n hn)
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at h
  rw [h, quartic, Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one]
  ring

private def offsetCoeff (n : ℕ) : ℚ :=
  if n = 0 then 0 else quartic (n : ℚ)

end Problem

open Problem PowerSeries in
theorem solution :
    PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) * (1 - X) ^ 5 =
      X * (2 + 31 * X - 7 * X ^ 2 - 3 * X ^ 3 + X ^ 4) ∧
    ∀ n : ℕ, 5 < n → (a n : ℤ) =
      5 * a (n - 1) - 10 * a (n - 2) + 10 * a (n - 3) - 5 * a (n - 4) + a (n - 5) := by
  constructor
  swap
  · intro n hn
    simp (disch := omega) only [cast_count, Nat.cast_sub, Nat.cast_one, Nat.cast_ofNat, quartic]
    ring
  · have hoffset : (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) = offsetCoeff := by
      funext n
      by_cases hn : n = 0
      · simp [offsetCoeff, hn]
      · simp [offsetCoeff, hn, cast_count n (by omega : 0 < n)]
    rw [hoffset]
    let A : PowerSeries ℚ := PowerSeries.mk offsetCoeff
    have hleft : A * (1 - X) ^ 5 =
        A - A * X ^ 1 * C 5 + A * X ^ 2 * C 10 - A * X ^ 3 * C 10 +
          A * X ^ 4 * C 5 - A * X ^ 5 := by
      simp only [map_ofNat]
      ring
    have hright : (X : PowerSeries ℚ) * (2 + 31 * X - 7 * X ^ 2 - 3 * X ^ 3 + X ^ 4) =
        C 2 * X ^ 1 + C 31 * X ^ 2 - C 7 * X ^ 3 - C 3 * X ^ 4 + X ^ 5 := by
      simp only [map_ofNat]
      ring
    change A * (1 - X) ^ 5 = _
    rw [hleft, hright]
    apply PowerSeries.ext
    intro d
    simp only [map_add, map_sub, coeff_mul_C, coeff_mul_X_pow', coeff_C,
      coeff_X_pow, A, coeff_mk]
    by_cases hd : d ≤ 5
    · interval_cases d <;> norm_num [offsetCoeff, quartic]
    · simp (disch := omega) only [offsetCoeff, if_pos, if_neg, Nat.cast_sub,
        Nat.cast_one, Nat.cast_ofNat]
      unfold quartic
      ring
