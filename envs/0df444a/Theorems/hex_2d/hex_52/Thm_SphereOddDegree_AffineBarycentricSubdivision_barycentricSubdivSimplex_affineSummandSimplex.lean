-- Prove2me | Theorems.hex_2d.hex_52.Thm_SphereOddDegree_AffineBarycentricSubdivision_barycentricSubdivSimplex_affineSummandSimplex
-- name    : SphereOddDegree.AffineBarycentricSubdivision.barycentricSubdivSimplex_affineSummandSimplex
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:16:33.863649+00:00
-- url     : https://prove2.me/theorems/2d527437-121e-5e67-b417-d9e120662472
-- title:
--   Affine Barycentric Subdivision: barycentric Subdiv Simplex affine Summand Simplex
-- statement:
--   The Affine Barycentric Subdivision construction uses the barycentric Subdiv Simplex affine Summand Simplex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/IteratedSubdivisionSmallSimplex.lean#L205-L211
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/IteratedSubdivisionSmallSimplex.lean#L205-L211

import Definitions.hex_40.hex_39.Def_NRR_OddSphereDegree_AlgebraicTopology_SmallChains
import Definitions.hex_58.hex_33.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionDiameter
import Definitions.hex_b7.hex_f4.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionIter
import Definitions.hex_71.hex_b9.Def_NRR_OddSphereDegree_AlgebraicTopology_SingularSimplexLebesgueNumber
import Mathlib
import Definitions.hex_bc.hex_81.Def_NRR_OddSphereDegree_AlgebraicTopology_IteratedSubdivisionSmallSimplex
set_option autoImplicit true
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.deprecated false
open scoped BigOperators
open CategoryTheory AlgebraicTopology Finset
open SphereOddDegree.AffineBarycentricSubdivision
open SphereOddDegree.BarycentricSubdivisionDiameter
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
variable {X : TopCat.{0}}

theorem SphereOddDegree.AffineBarycentricSubdivision.barycentricSubdivSimplex_affineSummandSimplex (n N : ℕ)
    (σ : singularSimplices X n) (ρs : Fin N → Equiv.Perm (Fin (n + 1)))
    (π : Equiv.Perm (Fin (n + 1))) :
    barycentricSubdivSimplex X n π (affineSummandSimplex n N σ ρs)
      = affineSummandSimplex n (N + 1) σ (Fin.snoc ρs π) := by sorry
