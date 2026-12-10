-- Prove2me | solution 1 for MindUpload.BinnedAuc.exactWinCountsFromTwoScoreBins
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-10T09:38:19.671076+00:00
-- url     : https://prove2.me/submissions/b1f1ed7d-003c-4d79-a2da-f32c55a47be6

import Mathlib.Data.Nat.Basic
import Mathlib.Data.List.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

private lemma sum_le_length_mul : ∀ (xs : List ℕ) (b : ℕ),
    (∀ x ∈ xs, x ≤ b) → xs.sum ≤ xs.length * b := by
  intro xs
  induction xs with
  | nil => intro b _; simp
  | cons y ys ih =>
      intro b h
      have hy : y ≤ b := h y (by simp)
      have hys : ys.sum ≤ ys.length * b :=
        ih b (fun x hx => h x (List.mem_cons_of_mem y hx))
      have hlen : (y :: ys).length * b = ys.length * b + b := by
        simp only [List.length_cons]
        ring
      simp only [List.sum_cons]
      omega

private lemma exists_decreasing :
    ∀ (n cap S : ℕ), S ≤ n * cap →
      ∃ xs : List ℕ, xs.length = n ∧ xs.sum = S ∧
        xs.Pairwise (fun x y => y ≤ x) ∧ ∀ x ∈ xs, x ≤ min cap S := by
  intro n
  induction n with
  | zero =>
      intro cap S hS
      have hS0 : S = 0 := by simpa using hS
      subst hS0
      exact ⟨[], rfl, rfl, List.Pairwise.nil, by simp⟩
  | succ n ih =>
      intro cap S hS
      have hsucc : (n + 1) * cap = n * cap + cap := by ring
      set a := min cap S with ha_def
      have ha_le_cap : a ≤ cap := min_le_left _ _
      have ha_le_S : a ≤ S := min_le_right _ _
      have htail_le : S - a ≤ n * cap := by
        by_cases hcase : S ≤ cap
        · have ha : a = S := min_eq_right hcase
          omega
        · have ha : a = cap := min_eq_left (by omega)
          omega
      obtain ⟨ys, hlen, hsum, hpw, hmem⟩ := ih cap (S - a) htail_le
      have hmin_le_a : min cap (S - a) ≤ a := by
        by_cases hcase : S ≤ cap
        · have ha : a = S := min_eq_right hcase
          have h0 : S - a = 0 := by omega
          rw [h0]
          simp
        · have ha : a = cap := min_eq_left (by omega)
          rw [ha]
          exact min_le_left _ _
      refine ⟨a :: ys, by simp [hlen], ?_, ?_, ?_⟩
      · simp only [List.sum_cons, hsum]
        omega
      · rw [List.pairwise_cons]
        refine ⟨fun y hy => ?_, hpw⟩
        exact le_trans (hmem y hy) hmin_le_a
      · intro x hx
        rw [List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact le_refl a
        · exact le_trans (hmem x hx) hmin_le_a

theorem solution (pL nL pH nH W : ℕ) :
    (∃ l h : List ℕ,
      l.length = pL ∧ h.length = pH ∧
      l.Pairwise (fun x y => y ≤ x) ∧ h.Pairwise (fun x y => y ≤ x) ∧
      (∀ x ∈ l, x ≤ nL) ∧ (∀ x ∈ h, x ≤ nH) ∧
      W = pH * nL + l.sum + h.sum) ↔
    pH * nL ≤ W ∧ W ≤ pH * nL + pL * nL + pH * nH := by
  constructor
  · rintro ⟨l, h, hllen, hhlen, -, -, hlb, hhb, hW⟩
    have h1 : l.sum ≤ pL * nL := by
      have := sum_le_length_mul l nL hlb
      rwa [hllen] at this
    have h2 : h.sum ≤ pH * nH := by
      have := sum_le_length_mul h nH hhb
      rwa [hhlen] at this
    constructor <;> omega
  · intro h
    obtain ⟨hlo, hhi⟩ := h
    set T := W - pH * nL with hT_def
    set Sl := min T (pL * nL) with hSl_def
    set Sh := T - Sl with hSh_def
    have hT_hi : T ≤ pL * nL + pH * nH := by omega
    have hSl_le : Sl ≤ pL * nL := min_le_right _ _
    have hSl_le_T : Sl ≤ T := min_le_left _ _
    have hSh_le : Sh ≤ pH * nH := by
      by_cases hcase : T ≤ pL * nL
      · have hSeq : Sl = T := min_eq_left hcase
        omega
      · have hSeq : Sl = pL * nL := min_eq_right (by omega)
        omega
    obtain ⟨l, hllen, hlsum, hpwl, hlmem⟩ := exists_decreasing pL nL Sl hSl_le
    obtain ⟨hh, hhlen, hhsum, hpwh, hhmem⟩ := exists_decreasing pH nH Sh hSh_le
    refine ⟨l, hh, hllen, hhlen, hpwl, hpwh, ?_, ?_, ?_⟩
    · intro x hx
      exact le_trans (hlmem x hx) (min_le_left _ _)
    · intro x hx
      exact le_trans (hhmem x hx) (min_le_left _ _)
    · rw [hlsum, hhsum]
      omega
