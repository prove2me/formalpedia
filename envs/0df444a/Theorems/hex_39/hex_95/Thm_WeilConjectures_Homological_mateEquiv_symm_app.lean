-- Prove2me | Theorems.hex_39.hex_95.Thm_WeilConjectures_Homological_mateEquiv_symm_app
-- name    : WeilConjectures.Homological.mateEquiv_symm_app
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T22:00:26.568404+00:00
-- url     : https://prove2.me/theorems/3995b613-c22d-5957-9285-efb81274104c
-- title:
--   Components of the mate of a square of functors
-- statement:
--   For adjunctions $L_1\dashv R_1$, $L_2\dashv R_2$ and $\beta:G\circ R_1\to R_2\circ H$, the mate $L_2\circ G\to H\circ L_1$ has component at $c$ given by $L_2G$ of the unit $c\to R_1L_1c$, then $L_2(\beta_{L_1c})$, then the counit of $L_2\dashv R_2$ at $H(L_1c)$.
-- source:
--   J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, (3.3.5)–(3.3.7), pp. 90–91 (conjugate maps, characterized by units and counits); Stacks Project, chapter Categories (chapter PDF compiled 2026-07-14), Lemma 4.24.8 (tag 0B65), p. 38. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits DerivedCategory
open AlgebraicGeometry
variable {C D E F : Type*} [Category* C] [Category* D] [Category* E] [Category* F]
  {G : C ⥤ E} {H : D ⥤ F} {L₁ : C ⥤ D} {R₁ : D ⥤ C} {L₂ : E ⥤ F} {R₂ : F ⥤ E}
  (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂)

theorem WeilConjectures.Homological.mateEquiv_symm_app (β : R₁ ⋙ G ⟶ H ⋙ R₂) (c : C) :
    ((mateEquiv adj₁ adj₂).symm β).app c =
      L₂.map (G.map (adj₁.unit.app c)) ≫ L₂.map (β.app (L₁.obj c)) ≫
        adj₂.counit.app (H.obj (L₁.obj c)) := by sorry
