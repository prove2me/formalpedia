-- Prove2me | Theorems.hex_35.hex_d3.Thm_WeilConjectures_Etale_restrCompIso_id_left
-- name    : WeilConjectures.Etale.restrCompIso_id_left
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:58:16.684541+00:00
-- url     : https://prove2.me/theorems/35d37f01-7a09-56e1-bb5b-d26850462bc6
-- title:
--   Unit axiom for the composition of étale restrictions
-- statement:
--   For an étale $u:X\to T$, $(1u)^*\cong 1^*u^*$ followed by $1^*\cong\mathrm{id}$ and the unitor is the transport along $1\circ u=u$.
-- source:
--   J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, (3.6.5), condition 1) (normalization), p. 111; SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, 3.3.2, p. 195, and 3.3.3, p. 199 (pseudofunctors and their cocycle conditions). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_6b.hex_b1.Def_WeilConjectures_Etale_SplitCovers

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open private FiniteFields.Etale.smallEtaleBaseChangeIdIso from Definitions.hex_cf.hex_4b.Def_FiniteFields_Etale_FunctorialityIdentity
variable {X : Scheme.{0}}

theorem WeilConjectures.Etale.restrCompIso_id_left {T : Scheme.{0}} (u : X ⟶ T) [Etale u] :
    (restrCompIso (𝟙 X) u).hom ≫ Functor.whiskerLeft (restr u) (restrIdIso X).hom ≫
        (Functor.rightUnitor (restr u)).hom =
      eqToHom (by simp only [Category.id_comp]) := by sorry
