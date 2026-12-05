-- Prove2me | Theorems.hex_21.hex_2c.Thm_WeilConjectures_Homological_mateEquiv_eq_of_unit
-- name    : WeilConjectures.Homological.mateEquiv_eq_of_unit
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T03:25:32.104144+00:00
-- url     : https://prove2.me/theorems/212c3ccd-30d8-5153-9a3c-446e5d424376
-- title:
--   A mate is determined by its compatibility with the units
-- statement:
--   For adjunctions $L_1\dashv R_1$, $L_2\dashv R_2$, two-squares $\alpha$ and $\beta$: if for every $c$, $G$ of the unit of $L_1\dashv R_1$ followed by $\beta_{L_1c}$ equals the unit of $L_2\dashv R_2$ at $Gc$ followed by $R_2(\alpha_c)$, then $\beta$ is the mate of $\alpha$.
--   A *two-square* (`TwoSquare T L R B`) is a natural transformation $T\circ R\to L\circ B$; `hComp`/`vComp` paste two-squares, and `whiskerLeft`/`whiskerRight`/`whiskerTop`/`whiskerBottom` compose them with natural transformations.
-- source:
--   J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, (3.3.5)–(3.3.7), pp. 90–91 (conjugate maps, characterized by units and counits). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
variable {C D E F : Type*} [Category* C] [Category* D] [Category* E] [Category* F]
  {G : C ⥤ E} {H : D ⥤ F} {L₁ : C ⥤ D} {R₁ : D ⥤ C} {L₂ : E ⥤ F} {R₂ : F ⥤ E}
  (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂)

theorem WeilConjectures.Homological.mateEquiv_eq_of_unit (α : TwoSquare G L₁ L₂ H) (β : TwoSquare R₁ H G R₂)
    (h : ∀ c, G.map (adj₁.unit.app c) ≫ β.app (L₁.obj c) =
      adj₂.unit.app (G.obj c) ≫ R₂.map (α.app c)) :
    mateEquiv adj₁ adj₂ α = β := by sorry
