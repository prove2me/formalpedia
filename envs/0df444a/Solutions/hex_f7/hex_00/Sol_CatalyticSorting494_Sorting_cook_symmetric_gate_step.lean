-- Prove2me | solution 1 for CatalyticSorting494.Sorting.cook_symmetric_gate_step
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T10:49:38.464976+00:00
-- url     : https://prove2.me/submissions/643c07d1-aead-44de-b5c4-8c2426b8b41f

import Mathlib


theorem solution {N m : ℕ} (f s : ℕ) (hfm : f < m) (hs : s ≤ f)
    (table : ℕ → Bool) (H : ZMod m → ZMod N) (R : ZMod N) (i : ZMod m) :
    R - H i + (H i + (((Finset.range (f + 1)).filter
        (fun t => table t = true ∧ i = (i + (s : ZMod m)) - (t : ZMod m))).card : ZMod N)) =
      R + (if table s then 1 else 0) := by
  have key : (Finset.range (f + 1)).filter
      (fun t => table t = true ∧ i = i + (s : ZMod m) - (t : ZMod m)) =
      if table s then {s} else ∅ := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨ht, htab, heq⟩
      have h2 : ((t : ℕ) : ZMod m) = (s : ZMod m) := by
        linear_combination heq
      rw [ZMod.natCast_eq_natCast_iff'] at h2
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h2
      subst h2
      simp [htab]
    · intro h
      split_ifs at h with hst
      · rw [Finset.mem_singleton] at h
        subst h
        exact ⟨by omega, hst, by ring⟩
      · simp at h
  rw [key]
  split_ifs
  · simp; ring
  · simp

