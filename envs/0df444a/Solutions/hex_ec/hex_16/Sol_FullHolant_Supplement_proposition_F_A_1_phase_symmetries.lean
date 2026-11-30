-- Prove2me | solution 1 for FullHolant.Supplement.proposition_F_A_1_phase_symmetries
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T12:04:47.687508+00:00
-- url     : https://prove2.me/submissions/9f0bb289-a878-4b10-bf99-17a8a9a70039

import Mathlib

theorem solution :
    (∀ g : Equiv.Perm (ZMod 3), ∃ a : ZMod 3, ∃ e : ZMod 3, (e = 1 ∨ e = -1) ∧ ∀ k, g k = e * k + a) ∧
    (∀ a a' e e' : ZMod 3, (e = 1 ∨ e = -1) → (e' = 1 ∨ e' = -1) →
        (∀ k : ZMod 3, e * k + a = e' * k + a') → a = a' ∧ e = e') ∧
    Fintype.card (Equiv.Perm (ZMod 3)) = 6 ∧
    Function.Bijective (fun t : Fin 4 → ZMod 3 =>
      (fun j : Fin 4 => ∑ i : Fin 4,
        (!![(1 : ZMod 3), 1, 1, 1; 1, 1, -1, -1; 1, -1, 1, -1; 1, -1, -1, 1]) j i * t i)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro g
    refine ⟨g 0, g 1 - g 0, ?_, ?_⟩
    · have h01 : g 1 ≠ g 0 := fun h => by simpa using g.injective h
      have key : ∀ x y : ZMod 3, y ≠ x → y - x = 1 ∨ y - x = -1 := by decide
      exact key _ _ h01
    · have key : ∀ x y z : ZMod 3, x ≠ y → x ≠ z → y ≠ z →
          ∀ k : ZMod 3, (if k = 0 then x else if k = 1 then y else z) = (y - x) * k + x := by decide
      intro k
      have n02 : (0 : ZMod 3) ≠ 2 := by decide
      have n12 : (1 : ZMod 3) ≠ 2 := by decide
      have h := key (g 0) (g 1) (g 2) (fun h => by simpa using g.injective h)
        (fun h => n02 (g.injective h)) (fun h => n12 (g.injective h)) k
      rw [← h]
      fin_cases k <;> rfl
  · decide
  · rw [Fintype.card_perm, ZMod.card]; rfl
  · rw [← Finite.injective_iff_bijective]
    decide
