-- Prove2me | solution 1 for Sublemma.OEIS.oeis_a002123
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-17T03:08:26.663675+00:00
-- url     : https://prove2.me/submissions/349da94d-644e-4e63-8697-6ee2faae465d

import Mathlib
import Definitions.hex_db.hex_ec.Def_Sublemma_Rem_oeis_A002123

set_option autoImplicit false

open Problem

theorem solution : ∃! a : ℕ → ℤ, IsA002123 a := by
  classical
  let F : ∀ n : ℕ, (∀ m : ℕ, m < n → ℤ) → ℤ := fun n IH =>
    if n ≤ 2 then 0 else
      (if Nat.Prime n then (n : ℤ) else 0) -
        ∑ q ∈ (Finset.range n).filter (fun q => Nat.Prime q ∧ 3 ≤ q),
          (if h : n - q < n then IH (n - q) h else 0)
  have hfix : ∀ n, WellFounded.fix Nat.lt_wfRel.wf F n =
      F n (fun m _ => WellFounded.fix Nat.lt_wfRel.wf F m) := fun n =>
    WellFounded.fix_eq _ _ _
  refine ⟨WellFounded.fix Nat.lt_wfRel.wf F, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [hfix]; simp [F]
  · rw [hfix]; simp [F]
  · rw [hfix]; simp [F]
  · intro n hn
    rw [hfix n]
    simp only [F]
    rw [if_neg (by omega)]
    have : ∀ q ∈ (Finset.range n).filter (fun q => Nat.Prime q ∧ 3 ≤ q),
        (if h : n - q < n then WellFounded.fix Nat.lt_wfRel.wf F (n - q) else 0) =
          WellFounded.fix Nat.lt_wfRel.wf F (n - q) := by
      intro q hq
      have := (Finset.mem_filter.1 hq).2.2
      rw [dif_pos (by omega)]
    rw [Finset.sum_congr rfl this, Nat.cast_ite, Nat.cast_zero]
    ring
  · intro b ⟨hb0, hb1, hb2, hbn⟩
    funext n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      rw [hfix n]
      simp only [F]
      by_cases h2 : n ≤ 2
      · rw [if_pos h2]
        interval_cases n <;> assumption
      · rw [if_neg h2]
        have h := hbn n (by omega)
        have : ∀ q ∈ (Finset.range n).filter (fun q => Nat.Prime q ∧ 3 ≤ q),
            (if h : n - q < n then WellFounded.fix Nat.lt_wfRel.wf F (n - q) else 0) =
              b (n - q) := by
          intro q hq
          have := (Finset.mem_filter.1 hq).2.2
          have hq' := (Finset.mem_filter.1 hq).1
          rw [Finset.mem_range] at hq'
          rw [dif_pos (by omega)]
          exact (ih (n - q) (by omega)).symm ▸ rfl
        rw [Nat.cast_ite, Nat.cast_zero] at h
        rw [Finset.sum_congr rfl this]
        linarith
