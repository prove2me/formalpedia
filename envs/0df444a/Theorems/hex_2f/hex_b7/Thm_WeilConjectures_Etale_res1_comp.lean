-- Prove2me | Theorems.hex_2f.hex_b7.Thm_WeilConjectures_Etale_res1_comp
-- name    : WeilConjectures.Etale.res1_comp
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T18:00:12.333768+00:00
-- url     : https://prove2.me/theorems/2fb7d101-8228-5f80-b1eb-2f5f1485a0c6
-- title:
--   Restriction in $H^1$ is functorial
-- statement:
--   For $h:Z\to Y$, $g:Y\to X$ and $M$ finite, restriction along $h\circ g$ is restriction along $g$ followed by restriction along $h$.
--
--   Here $H^1(X,M)=\operatorname{Ext}^1(\mathbb Z_X,M_X)$ on the small étale site (Lean `H1`), and `res1` is the restriction map along a morphism.
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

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

theorem WeilConjectures.Etale.res1_comp {X Y Z : Scheme.{u}} (g : Y ⟶ X) (h : Z ⟶ Y) (M : Ab.{u + 1}) [Finite M]
    (ξ : H1 X M) : res1 (h ≫ g) M ξ = res1 h M (res1 g M ξ) := by sorry
