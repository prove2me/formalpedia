-- Prove2me | solution 1 for PrescribedPointCount.exists_isElliptic_trace_eq_of_not_dvd_pos_p2_t1
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T00:48:13.402809+00:00
-- url     : https://prove2.me/submissions/4c83b697-3eda-40f4-af26-46d66a663dbc

import Mathlib

theorem solution :
    ∃ E : WeierstrassCurve (ZMod 2), E.IsElliptic ∧
      (2 : ℤ) + 1 - (Nat.card E.toAffine.Point : ℤ) = 1 := by
  let E : WeierstrassCurve (ZMod 2) := ⟨1, 1, 0, 0, 1⟩
  have hS : ∀ x y : ZMod 2, E.toAffine.Nonsingular x y ↔ (x = 0 ∧ y = 1) := by
    have key : ∀ x y : ZMod 2, (y ^ 2 + 1 * x * y + 0 * y = x ^ 3 + 1 * x ^ 2 + 0 * x + 1 ∧
        (1 * y - (3 * x ^ 2 + 2 * 1 * x + 0) ≠ 0 ∨ 2 * y + 1 * x + 0 ≠ 0)) ↔ (x = 0 ∧ y = 1) := by
      decide
    intro x y
    rw [WeierstrassCurve.Affine.nonsingular_iff', WeierstrassCurve.Affine.equation_iff]
    exact key x y
  refine ⟨E, ⟨?_⟩, ?_⟩
  · rw [isUnit_iff_ne_zero]; decide
  · let e : E.toAffine.Point ≃ Option Unit :=
      { toFun := fun P => match P with
          | .zero => none
          | .some _ _ _ => some ()
        invFun := fun o => match o with
          | none => .zero
          | some _ => .some 0 1 ((hS 0 1).mpr ⟨rfl, rfl⟩)
        left_inv := by
          intro P
          cases P with
          | zero => rfl
          | some x y h =>
            obtain ⟨rfl, rfl⟩ := (hS x y).mp h
            rfl
        right_inv := by intro o; cases o <;> rfl }
    rw [Nat.card_congr e]
    simp


