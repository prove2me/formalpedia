-- Prove2me | solution 1 for MindUpload.Distributed.robustReplicaDiameter_iff_majority
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T20:09:36.192352+00:00
-- url     : https://prove2.me/submissions/f19eb3c5-f447-4f24-8657-b724f971d0a7

import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Linarith

theorem solution
    (n q : ℕ) (ε D : ℝ) (he : 0 ≤ ε) (hq : q ≤ n) :
    let fits := fun (r : Fin n → ℝ) (t : ℝ) =>
      ∃ A : Finset (Fin n), q ≤ A.card ∧ ∀ i ∈ A, |r i - t| ≤ ε
    (∀ (r : Fin n → ℝ) (t u : ℝ), fits r t → fits r u → |t - u| ≤ D)
      ↔ n < 2 * q ∧ 2 * ε ≤ D := by
  intro fits
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · by_contra hn
      have h2 : q + q ≤ n := by omega
      let r : Fin n → ℝ := fun i => if i.val < q then 0 else |D| + 1
      have hA : fits r 0 := by
        refine ⟨Finset.univ.map (Fin.castLEEmb hq), by simp, ?_⟩
        intro i hi
        simp only [Finset.mem_map, Finset.mem_univ, true_and] at hi
        obtain ⟨j, rfl⟩ := hi
        simp [r, he]
      have hB : fits r (|D| + 1) := by
        refine ⟨Finset.univ.map ((Fin.natAddEmb q).trans (Fin.castLEEmb h2)), by simp, ?_⟩
        intro i hi
        simp only [Finset.mem_map, Finset.mem_univ, true_and] at hi
        obtain ⟨j, rfl⟩ := hi
        simp [r, he]
      have := h r 0 (|D| + 1) hA hB
      rw [zero_sub, abs_neg, abs_of_pos (by positivity)] at this
      linarith [le_abs_self D]
    · have hf : ∀ t, |t| ≤ ε → fits (fun _ => 0) t := fun t ht =>
        ⟨Finset.univ, by simpa using hq, fun i _ => by simpa [abs_sub_comm] using ht⟩
      have := h (fun _ => 0) ε (-ε) (hf ε (by rw [abs_of_nonneg he]))
        (hf (-ε) (by rw [abs_neg, abs_of_nonneg he]))
      rw [sub_neg_eq_add, abs_of_nonneg (by linarith)] at this
      linarith
  · rintro ⟨hn, hD⟩ r t u ⟨A, hA, hAr⟩ ⟨B, hB, hBr⟩
    have hAB : (A ∩ B).Nonempty := by
      rw [← Finset.card_pos]
      have h1 := Finset.card_union_add_card_inter A B
      have h2 : (A ∪ B).card ≤ n := by simpa using Finset.card_le_univ (A ∪ B)
      omega
    obtain ⟨i, hi⟩ := hAB
    rw [Finset.mem_inter] at hi
    have h1 := hAr i hi.1
    have h2 := hBr i hi.2
    calc |t - u| = |(r i - u) - (r i - t)| := by congr 1; linarith
      _ ≤ |r i - u| + |r i - t| := abs_sub _ _
      _ ≤ D := by linarith
