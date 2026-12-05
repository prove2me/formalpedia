-- Prove2me | Theorems.hex_42.hex_36.Thm_AlgebraicGeometry_etaleScheme_thickening_equivalence_functor
-- name    : AlgebraicGeometry.etaleScheme_thickening_equivalence_functor
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T07:26:53.13475+00:00
-- url     : https://prove2.me/theorems/423651f3-0c8b-5bb4-90b3-585db1b3c325
-- title:
--   The equivalence of étale sites along a thickening is base change
-- statement:
--   Let $i:S_0\to S$ be a closed immersion which is surjective (a thickening). The functor of the equivalence between étale $S$-schemes and étale $S_0$-schemes (Lean `etaleScheme_thickening_equivalence i`) is the base change functor $X\mapsto X\times_SS_0$ of small étale sites.
-- source:
--   Stacks Project, chapter Étale Morphisms of Schemes (chapter PDF compiled 2026-07-14), Theorem 15.1 (tag 025H), p. 16–17. Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Theorem 45.2 (tag 04DZ), p. 65. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Definitions.hex_ad.hex_80.Def_AlgebraicGeometry_EtaleSchemeThickeningEquivalenceHeavy
import Mathlib

set_option autoImplicit false
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open FiniteFields.Etale

theorem AlgebraicGeometry.etaleScheme_thickening_equivalence_functor
    {S0 S : Scheme.{u}} (i : S0 ⟶ S) [IsClosedImmersion i] [Surjective i] :
    (AlgebraicGeometry.etaleScheme_thickening_equivalence i).functor =
      smallEtaleBaseChange i := by sorry
