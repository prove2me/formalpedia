-- Prove2me | Theorems.hex_3e.hex_85.Thm_WeilConjectures_Etale_algebraicHenselization_existsUnique_lift
-- name    : WeilConjectures.Etale.algebraicHenselization_existsUnique_lift
-- status  : Proved
-- author  : @Idealson
-- created : 2026-11-30T14:55:39.760774+00:00
-- url     : https://prove2.me/theorems/3e85bae8-cca8-53e2-82e1-0ed4e2c59723
-- title:
--   Universal property of the algebraic henselization for ind-étale algebras
-- statement:
--   Let $f:A\to C$ be a ring map, $D$ an ind-étale $A$-algebra and $g:D\to C$ a ring map with $g|_A=f$. There is a unique $A$-algebra map $h:D\to\mathrm{Hens}(f)$ to the algebraic henselization of $f$ with $\mathrm{counit}\circ h=g$.
-- source:
--   Auxiliary lemma of this formalization (commutative algebra, no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_23.hex_a2.Def_FiniteFields_Etale_AlgebraicHenselization
import Definitions.hex_3d.hex_39.Def_FiniteFields_Etale_IndEtale
import Definitions.hex_25.hex_8c.Def_WeilConjectures_Etale_HenselizationPair

open WeilConjectures
open WeilConjectures.Etale
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option linter.style.haveILetI false
open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct
open private henselizationToTarget coreHenselizationHomEquivAtAlgebraMap QuotientImplementation.algebraicHenselizationCounit_surjective QuotientImplementation.algebraicHenselizationCounit_ker from Definitions.hex_23.hex_a2.Def_FiniteFields_Etale_AlgebraicHenselization
universe u
variable {A C : Type u} [CommRing A] [CommRing C]

theorem WeilConjectures.Etale.algebraicHenselization_existsUnique_lift (f : A →+* C) {D : Type u} [CommRing D]
    [Algebra A D] (hD : (algebraMap A D).IsIndEtale) (g : D →+* C)
    (hg : g.comp (algebraMap A D) = f) :
    ∃! h : D →ₐ[A] algebraicHenselization f,
      (algebraicHenselizationCounit f).comp h.toRingHom = g := by sorry
