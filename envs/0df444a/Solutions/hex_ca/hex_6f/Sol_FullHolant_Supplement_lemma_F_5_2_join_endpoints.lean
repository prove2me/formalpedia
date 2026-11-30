-- Prove2me | solution 1 for FullHolant.Supplement.lemma_F_5_2_join_endpoints
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T17:22:36.83604+00:00
-- url     : https://prove2.me/submissions/dc7331be-599a-4579-bb38-59d1f5bdc9e2

import Mathlib

set_option autoImplicit false

open Finset

theorem solution (d : ℕ) (P N : (Fin d → Bool) → (Fin d → Bool) → ℂ)
    (hP : ∀ a y, P a y ≠ 0 →
      (univ.filter (fun i => a i = true)).card + (univ.filter (fun i => y i = true)).card = 0 ∨
      (univ.filter (fun i => a i = true)).card + (univ.filter (fun i => y i = true)).card = d ∨
      (univ.filter (fun i => a i = true)).card + (univ.filter (fun i => y i = true)).card = 2 * d)
    (hN : ∀ a y, N a y ≠ 0 →
      (univ.filter (fun i => a i = true)).card + (univ.filter (fun i => y i = true)).card = 0 ∨
      (univ.filter (fun i => a i = true)).card + (univ.filter (fun i => y i = true)).card = d ∨
      (univ.filter (fun i => a i = true)).card + (univ.filter (fun i => y i = true)).card = 2 * d)
    (hP0 : P (fun _ => false) (fun _ => false) = 0)
    (hN1 : N (fun _ => true) (fun _ => true) = 0) :
    (∑ y, P (fun _ => false) y * N (fun _ => false) (fun i => !y i)) =
        P (fun _ => false) (fun _ => true) * N (fun _ => false) (fun _ => false) ∧
    (∑ y, P (fun _ => true) y * N (fun _ => true) (fun i => !y i)) =
        P (fun _ => true) (fun _ => true) * N (fun _ => true) (fun _ => false) ∧
    (∀ (n : ℂ) (a a' : Fin d → Bool),
      (∑ y, ∑ y', P a y * P a' y' *
          (if (fun i => !y i) = (fun _ => false) ∧ (fun i => !y' i) = (fun _ => false)
            then n else 0)) =
        n * P a (fun _ => true) * P a' (fun _ => true)) := by
  -- weight facts
  have wle : ∀ y : Fin d → Bool, (univ.filter (fun i => y i = true)).card ≤ d := by
    intro y
    calc _ ≤ (univ : Finset (Fin d)).card := card_filter_le _ _
      _ = d := by simp
  have wd : ∀ y : Fin d → Bool, (univ.filter (fun i => y i = true)).card = d → y = fun _ => true := by
    intro y h
    have h' : (univ.filter (fun i => y i = true)) = univ := by
      apply Finset.eq_univ_of_card
      simpa using h
    funext i
    have : i ∈ univ.filter (fun i => y i = true) := by rw [h']; exact mem_univ i
    simpa using this
  have w0 : ∀ y : Fin d → Bool, (univ.filter (fun i => y i = true)).card = 0 → y = fun _ => false := by
    intro y h
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h
    funext i
    simpa using h (mem_univ i)
  have wfalse : (univ.filter (fun i : Fin d => (fun _ => false : Fin d → Bool) i = true)).card = 0 := by
    simp
  have wtrue : (univ.filter (fun i : Fin d => (fun _ => true : Fin d → Bool) i = true)).card = d := by
    simp
  have wneg : ∀ y : Fin d → Bool, (univ.filter (fun i => (!y i) = true)).card
      + (univ.filter (fun i => y i = true)).card = d := by
    intro y
    have := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin d))) (fun i => y i = true)
    simp only [card_univ, Fintype.card_fin] at this
    rw [add_comm]
    convert this using 3
    ext i; simp
  refine ⟨?_, ?_, ?_⟩
  · rw [Finset.sum_eq_single (fun _ => true)]
    · congr 1
    · intro y _ hy
      have : P (fun _ => false) y = 0 := by
        by_contra hne
        have h := hP _ _ hne
        rw [wfalse, zero_add] at h
        rcases h with h | h | h
        · exact hne (by rw [w0 y h]; exact hP0)
        · exact hy (wd y h)
        · have := wle y
          exact hy (wd y (by omega))
      rw [this, zero_mul]
    · intro h; exact absurd (mem_univ _) h
  · rw [Finset.sum_eq_single (fun _ => true)]
    · congr 1
    · intro y _ hy
      have : N (fun _ => true) (fun i => !y i) = 0 := by
        by_contra hne
        have h := hN _ _ hne
        rw [wtrue] at h
        have hw := wneg y
        have hle := wle (fun i => !y i)
        rcases h with h | h | h
        · -- d + w = 0 ⇒ d = 0, w = 0
          have h0 : (univ.filter (fun i => y i = true)).card = d := by omega
          exact hy (wd y h0)
        · have h0 : (univ.filter (fun i => (!y i) = true)).card = 0 := by omega
          have := w0 _ h0
          apply hy
          funext i
          have := congrFun this i
          simpa using this
        · have h0 : (univ.filter (fun i => (!y i) = true)).card = d := by omega
          have h1 := wd _ h0
          apply hne
          rw [h1]; exact hN1
      rw [this, mul_zero]
    · intro h; exact absurd (mem_univ _) h
  · intro n a a'
    have key : ∀ y : Fin d → Bool, ((fun i => !y i) = (fun _ => false)) ↔ y = fun _ => true := by
      intro y
      constructor
      · intro h; funext i; have := congrFun h i; simpa using this
      · intro h; subst h; funext i; simp
    simp_rw [key]
    rw [Finset.sum_eq_single (fun _ => true)]
    · rw [Finset.sum_eq_single (fun _ => true)]
      · simp; ring
      · intro y _ hy; simp [hy]
      · intro h; exact absurd (mem_univ _) h
    · intro y _ hy
      apply Finset.sum_eq_zero
      intro y' _
      simp [hy]
    · intro h; exact absurd (mem_univ _) h
