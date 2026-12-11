-- Prove2me | solution 1 for WeightedUnionClosed.admissible_comp_monotone
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T13:39:13.424088+00:00
-- url     : https://prove2.me/submissions/1c66cb63-81be-4bbf-9c2d-ecbcc2fda3ed

import Definitions.hex_73.hex_32.Def_WeightedUnionClosedCore_9CASZE

open WeightedUnionClosed

theorem solution {α : Type} (J : JoinSemilattice α) (w : α → Nat)
    (φ : Nat → Nat) (hφ : ∀ x y, x ≤ y → φ x ≤ φ y) (hw : IsAdmissible J w) :
    IsAdmissible J (fun a => φ (w a)) := by
  intro a b
  have h := hw a b
  show min (φ (w a)) (φ (w b)) ≤ φ (w (J.join a b))
  rcases Nat.le_total (w a) (w b) with h1 | h1
  · rw [Nat.min_eq_left h1] at h
    exact Nat.le_trans (Nat.min_le_left _ _) (hφ _ _ (by omega))
  · rw [Nat.min_eq_right h1] at h
    exact Nat.le_trans (Nat.min_le_right _ _) (hφ _ _ (by omega))
