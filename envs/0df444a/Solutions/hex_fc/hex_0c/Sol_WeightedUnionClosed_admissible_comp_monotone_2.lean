-- Prove2me | solution 2 for WeightedUnionClosed.admissible_comp_monotone
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T13:39:36.205168+00:00
-- url     : https://prove2.me/submissions/2a6886fa-81fb-4f19-a17f-ce148336206b

import Definitions.hex_73.hex_32.Def_WeightedUnionClosedCore_9CASZE

open WeightedUnionClosed

theorem solution {α : Type} (J : JoinSemilattice α) (w : α → Nat)
    (φ : Nat → Nat) (hφ : ∀ x y, x ≤ y → φ x ≤ φ y) (hw : IsAdmissible J w) :
    IsAdmissible J (fun a => φ (w a)) := by
  intro a b
  have h1 : min (φ (w a)) (φ (w b)) ≤ φ (min (w a) (w b)) := by
    by_cases hab : w a ≤ w b
    · have hmin1 : min (w a) (w b) = w a := by omega
      have hφab : φ (w a) ≤ φ (w b) := hφ (w a) (w b) hab
      rw [hmin1]; omega
    · have hba : w b ≤ w a := by omega
      have hmin1 : min (w a) (w b) = w b := by omega
      have hφba : φ (w b) ≤ φ (w a) := hφ (w b) (w a) hba
      rw [hmin1]; omega
  exact Nat.le_trans h1 (hφ _ _ (hw a b))
