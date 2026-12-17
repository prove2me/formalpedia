-- Prove2me | solution 1 for GlobalTheory.KerClopen.comp_zsmul
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-12-14T07:47:50.929961+00:00
-- url     : https://prove2.me/submissions/3dcaefd0-82c6-430f-867d-685a98ef7227

import Mathlib
set_option maxHeartbeats 400000

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField

theorem solution : ∀ {S : Scheme.{0}} {L : Type} [AddCommGroup L] {G T T' : Over S} [GrpObj G]
    (e : L → (T ⟶ G)) (he : ∀ a c, e (a + c) = e a * e c) (h : T' ⟶ T) (n : ℤ) (a : L),
    h ≫ e (n • a) = (h ≫ e a) ^ n := by
  intro S L _ G T T' _ e he h n a
  let ψ : Multiplicative L →* (T' ⟶ G) :=
    MonoidHom.mk' (fun x => h ≫ e (Multiplicative.toAdd x)) (fun x y => by
      simp only [toAdd_mul, he]
      exact MonObj.comp_mul h _ _)
  have key := map_zpow ψ (Multiplicative.ofAdd a) n
  have e1 : (Multiplicative.ofAdd a) ^ n = Multiplicative.ofAdd (n • a) := (ofAdd_zsmul n a).symm
  rw [e1] at key
  exact key
