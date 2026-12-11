-- Prove2me | solution 1 for GlobalTheory.LocM.Tower.base_square
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T23:13:20.896169+00:00
-- url     : https://prove2.me/submissions/478b405a-8415-4ad3-ae4b-dbc0694f3f51

import Mathlib

open AlgebraicGeometry CategoryTheory Limits

theorem solution {S S' X X' F F' O O' T : Scheme.{0}} {j : S ⟶ X} {j' : S' ⟶ X'} {s : X ⟶ O} {s' : X' ⟶ O'}
    {q : S ⟶ F} {q' : S' ⟶ F'} {β : F ⟶ O} {β' : F' ⟶ O'} {b : O' ⟶ O} {τ : X' ⟶ X} {r : S' ⟶ S}
    {π' : X' ⟶ pullback s b} (h : j ≫ s = q ≫ β) (h' : j' ≫ s' = q' ≫ β') (e₁ : π' ≫ pullback.fst _ _ = τ)
    (e₂ : π' ≫ pullback.snd _ _ = s') (e₃ : j' ≫ τ = r ≫ j) (y : T ⟶ S') :
    ((y ≫ r) ≫ q) ≫ β = ((y ≫ q') ≫ β') ≫ b := by
  have hτ : τ ≫ s = s' ≫ b := by
    rw [← e₁, ← e₂, Category.assoc, Category.assoc, pullback.condition]
  calc ((y ≫ r) ≫ q) ≫ β = y ≫ r ≫ (q ≫ β) := by simp only [Category.assoc]
    _ = y ≫ (r ≫ j) ≫ s := by rw [← h]; simp only [Category.assoc]
    _ = y ≫ (j' ≫ τ) ≫ s := by rw [e₃]
    _ = y ≫ j' ≫ s' ≫ b := by rw [Category.assoc, hτ]
    _ = ((y ≫ q') ≫ β') ≫ b := by
      rw [← Category.assoc j', h']
      simp only [Category.assoc]
