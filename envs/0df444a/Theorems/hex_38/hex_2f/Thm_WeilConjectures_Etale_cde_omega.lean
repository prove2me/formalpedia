-- Prove2me | Theorems.hex_38.hex_2f.Thm_WeilConjectures_Etale_cde_omega
-- name    : WeilConjectures.Etale.cde_omega
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T03:32:09.158935+00:00
-- url     : https://prove2.me/theorems/382f168c-476c-58f9-8c2d-05b2e7fe4bc4
-- title:
--   A coherence identity for extension by zero along identities
-- statement:
--   For a scheme $X$, a sheaf $\Lambda$ and the equality $(1_X1_X)_!\Lambda=(1_X)_!\Lambda$, the composite of this equality, $(1_X)_!\cong\mathrm{id}$, its inverse twice and $(1_X1_X)_!\cong(1_X)_!(1_X)_!$ is the identity.
-- source:
--   J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, (3.6.4)$_*$, p. 110, and (3.6.10), p. 115 (the derived functors form $\Delta$-pseudofunctors). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_6b.hex_b1.Def_WeilConjectures_Etale_SplitCovers
import Definitions.hex_de.hex_ba.Def_WeilConjectures_Etale_DerivedInstances

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

theorem WeilConjectures.Etale.cde_omega (X : Scheme.{0}) (Λ : SmallEtaleAbelianSheaf X)
    (e : (shriek (𝟙 X ≫ 𝟙 X)).obj Λ = (shriek (𝟙 X)).obj Λ) :
    eqToHom e ≫ (shriekIdIso X).hom.app Λ ≫ ((shriekIdIso X).inv.app Λ ≫
      (shriekIdIso X).inv.app ((shriek (𝟙 X)).obj Λ) ≫ (shriekCompIso (𝟙 X) (𝟙 X)).inv.app Λ) = 𝟙 _ := by sorry
