-- Prove2me | Theorems.hex_20.hex_76.Thm_SphereOddDegree_iterHomotopyBoundaryTerm_eq_zero_of_full_cycle
-- name    : SphereOddDegree.iterHomotopyBoundaryTerm_eq_zero_of_full_cycle
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:17:47.932374+00:00
-- url     : https://prove2.me/theorems/2076fa98-e396-582d-884f-dccc72c6cc6c
-- title:
--   Sphere Odd Degree: iter Homotopy Boundary Term eq zero of full cycle
-- statement:
--   The Sphere Odd Degree construction uses the iter Homotopy Boundary Term eq zero of full cycle property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/SmallChainsHomologyInjectivity.lean#L59-L70
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/SmallChainsHomologyInjectivity.lean#L59-L70

import Mathlib
import Definitions.hex_f2.hex_15.Def_NRR_OddSphereDegree_AlgebraicTopology_SmallChainComplex
import Definitions.hex_f4.hex_dd.Def_NRR_OddSphereDegree_AlgebraicTopology_IteratedSubdivisionSmallChains
import Definitions.hex_74.hex_1d.Def_NRR_OddSphereDegree_AlgebraicTopology_IteratedSubdivisionHomotopySmall
import Definitions.hex_b7.hex_f4.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionIter
import Definitions.hex_61.hex_cd.Def_NRR_OddSphereDegree_AlgebraicTopology_SmallChainsHomologySurjectivity
import Definitions.hex_0c.hex_34.Def_NRR_OddSphereDegree_AlgebraicTopology_SmallChainsHomologyInjectivity
set_option autoImplicit true
open CategoryTheory Limits AlgebraicTopology
open SphereOddDegree.AffineBarycentricSubdivision
open SphereOddDegree
variable {R : Type} [CommRing R] {X : TopCat.{0}}
set_option linter.deprecated false

theorem SphereOddDegree.iterHomotopyBoundaryTerm_eq_zero_of_full_cycle
    (R : Type) [CommRing R] (X : TopCat.{0}) (N n : ℕ)
    (z : singularChainGroup R X n)
    (hz : ((singularChainComplex R X).d n ((ComplexShape.down ℕ).next n)).hom z = 0) :
    barycentricSubdivisionIterHomotopyBoundaryTerm R X N n z = 0 := by sorry
