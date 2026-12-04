-- Prove2me | solution 1 for LefebvreLemmas.geo_steinitz_dimension_one
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T08:51:37.736008+00:00
-- url     : https://prove2.me/submissions/909b6ea3-cbd9-441b-b093-9b799cbba096

import Mathlib

set_option autoImplicit false
theorem solution (l : List ℝ) (hl : ∀ x ∈ l, |x| ≤ 1) (hs : l.sum = 0) :
    ∃ l' : List ℝ, l'.Perm l ∧ ∀ k, |(l'.take k).sum| ≤ 1 := by
  classical
  have nonpos_sum (t : List ℝ) (ht : ∀ x ∈ t, x ≤ 0) : t.sum ≤ 0 := by
    induction t with
    | nil => simp
    | cons a b ih =>
      exact add_nonpos (ht a (by simp)) (ih (fun x hx => ht x (List.mem_cons_of_mem a hx)))
  have aux (n : ℕ) : ∀ (t : List ℝ) (s : ℝ), t.length = n → |s| ≤ 1 →
      (∀ x ∈ t, |x| ≤ 1) → s + t.sum = 0 →
      ∃ r : List ℝ, r.Perm t ∧ ∀ k : ℕ, |s + (r.take k).sum| ≤ 1 := by
    induction n with
    | zero =>
      intro t s hn hs ht hsum
      have ht0 : t = [] := List.length_eq_zero_iff.mp hn
      subst t
      exact ⟨[], List.Perm.refl _, fun k => by simpa using hs⟩
    | succ n ih =>
      intro t s hn hs ht hsum
      obtain ⟨x, hx, hstep⟩ : ∃ x ∈ t, |s + x| ≤ 1 := by
        rcases lt_trichotomy s 0 with hneg | hz | hpos
        · have hex : ∃ x ∈ t, 0 ≤ x := by
            by_contra h
            push_neg at h
            have hnon : t.sum ≤ 0 := nonpos_sum t (fun x hx => (h x hx).le)
            linarith
          obtain ⟨x,hx,hx0⟩ := hex
          exact ⟨x,hx,abs_le.mpr ⟨by linarith [(abs_le.mp hs).1], by linarith [(abs_le.mp (ht x hx)).2]⟩⟩
        · subst s
          cases t with
          | nil => simp at hn
          | cons a b => exact ⟨a, by simp, by simpa using ht a (by simp)⟩
        · have hex : ∃ x ∈ t, x ≤ 0 := by
            by_contra h
            push_neg at h
            have hnon : 0 ≤ t.sum := List.sum_nonneg (fun x hx => (h x hx).le)
            linarith
          obtain ⟨x,hx,hx0⟩ := hex
          exact ⟨x,hx,abs_le.mpr ⟨by linarith [(abs_le.mp (ht x hx)).1], by linarith [(abs_le.mp hs).2]⟩⟩
      have hp := List.perm_cons_erase hx
      have hlen := hp.length_eq
      simp only [List.length_cons] at hlen
      have heq := hp.sum_eq
      simp only [List.sum_cons] at heq
      obtain ⟨r,hr,hk⟩ := ih (t.erase x) (s+x) (by omega) hstep
        (fun z hz => ht z (hp.mem_iff.mpr (List.mem_cons_of_mem x hz))) (by linarith)
      refine ⟨x :: r, (hr.cons x).trans hp.symm, ?_⟩
      intro k
      cases k with
      | zero => simpa using hs
      | succ k => simpa only [List.take_succ_cons, List.sum_cons, add_assoc] using hk k
  obtain ⟨r,hr,hk⟩ := aux l.length l 0 rfl (by norm_num) hl (by simpa using hs)
  exact ⟨r, hr, fun k => by simpa using hk k⟩
