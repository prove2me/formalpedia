-- Prove2me | Theorems.hex_0b.hex_f3.Thm_WeilConjectures_Etale_exists_res1_eq_of_isLimit
-- name    : WeilConjectures.Etale.exists_res1_eq_of_isLimit
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T14:20:59.610077+00:00
-- url     : https://prove2.me/theorems/0bf3978e-8e0b-5a48-a719-25798dea2c8e
-- title:
--   $H^1$ of a limit is the colimit of the $H^1$ (surjectivity)
-- statement:
--   Under the hypotheses on $(E_i)$ and $X=\lim E_i$ above, every class in $H^1(X,M)$ is the restriction of a class in some $H^1(E_j,M)$.
--
--   Here $H^1(X,M)=\operatorname{Ext}^1(\mathbb Z_X,M_X)$ on the small étale site (Lean `H1`), and `res1` is the restriction map along a morphism.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 51.3 (tag 09YQ), p. 75. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_81.hex_84.Def_WeilConjectures_P1Proper_Torsor0A5G

open WeilConjectures WeilConjectures.Etale
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.P1Proper.Torsor0A5G
open WeilConjectures.Etale.CohPb
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
universe u

theorem WeilConjectures.Etale.exists_res1_eq_of_isLimit {Y : Scheme.{u}} {I : Type u} [SmallCategory I]
    [IsCofiltered I] {E : I ⥤ Y.Etale} {c : Cone (ProLim.Ed E)} (hc : IsLimit c)
    (p : c.pt ⟶ Y) (hp : ∀ i, c.π.app i ≫ (E.obj i).hom = p)
    [∀ {i j : I} (a : i ⟶ j), IsAffineHom (E.map a).left] [∀ i, CompactSpace (E.obj i).left]
    [∀ i, QuasiSeparatedSpace (E.obj i).left] (M : Ab.{u + 1}) (z : H1 c.pt M) :
    ∃ (j : I) (ξ : H1 (E.obj j).left M), res1 (c.π.app j) M ξ = z := by sorry
