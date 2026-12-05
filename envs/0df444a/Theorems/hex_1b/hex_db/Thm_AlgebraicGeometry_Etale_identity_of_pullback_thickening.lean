-- Prove2me | Theorems.hex_1b.hex_db.Thm_AlgebraicGeometry_Etale_identity_of_pullback_thickening
-- name    : AlgebraicGeometry.Etale.identity_of_pullback_thickening
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:03:15.549096+00:00
-- url     : https://prove2.me/theorems/1bdb44e6-bd6e-5141-b258-99d8a356d1af
-- title:
--   An endomorphism which is the identity over a thickening is the identity
-- statement:
--   Let $i:S_0\to S$ be a closed immersion which is surjective (a thickening). An endomorphism $a$ of an étale $S$-scheme whose base change to $S_0$ is the identity is the identity.
-- source:
--   Stacks Project, chapter Étale Morphisms of Schemes (chapter PDF compiled 2026-07-14), Theorem 15.1 (tag 025H), p. 16–17. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_cf.hex_4b.Def_FiniteFields_Etale_FunctorialityIdentity

set_option autoImplicit false
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open FiniteFields.Etale

theorem AlgebraicGeometry.Etale.identity_of_pullback_thickening
    {S0 S : Scheme.{u}} (i : S0 ⟶ S) [IsClosedImmersion i] [Surjective i]
    {X : S.Etale} (a : X ⟶ X)
    (ha : (smallEtaleBaseChange i).map a = 𝟙 ((smallEtaleBaseChange i).obj X)) :
    a = 𝟙 X := by sorry
