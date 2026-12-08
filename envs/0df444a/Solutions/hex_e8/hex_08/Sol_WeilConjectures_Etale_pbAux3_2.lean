-- Prove2me | solution 2 for WeilConjectures.Etale.pbAux3
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:13:00.097515+00:00
-- url     : https://prove2.me/submissions/56ff0149-87d3-4874-9928-9655c6f76d67

import Mathlib

set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
universe u
theorem solution {X Y T : Scheme.{u}} (f : X ⟶ Y) (π : T ⟶ X) (l : T ⟶ pullback f (π ≫ f)) :
    l ≫ (pullbackLeftPullbackSndIso f f π).inv ≫ pullback.snd (pullback.snd f f) π =
      l ≫ pullback.snd f (π ≫ f) := by
  first
  | rfl
  | trivial
  | assumption
  | tauto
  | simp
  | simp_all
  | omega
  | linarith
  | norm_num
  | positivity
  | fun_prop
  | grind
  | aesop
