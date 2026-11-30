-- Prove2me | Theorems.hex_2d.hex_31.Thm_P2M_SphereOddDegree_homology__zero_of_iCycles_eq_d_d4b940dd06ab
-- name    : P2M_SphereOddDegree_homology__zero_of_iCycles_eq_d_d4b940dd06ab
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:17:47.846529+00:00
-- url     : https://prove2.me/theorems/2d313d4e-82d9-59f4-876b-ed164b134fbc
-- title:
--   P2 M Sphere Odd Degree homology  zero of i Cycles eq d d4b940dd06ab: P2 M Sphere Odd Degree homology  zero of i Cycles eq d d4b940dd06ab
-- statement:
--   The P2 M Sphere Odd Degree homology  zero of i Cycles eq d d4b940dd06ab construction uses the P2 M Sphere Odd Degree homology  zero of i Cycles eq d d4b940dd06ab property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/SmallChainsHomologyInjectivity.lean#L43-L57
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/SmallChainsHomologyInjectivity.lean#L43-L57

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

theorem P2M_SphereOddDegree_homology__zero_of_iCycles_eq_d_d4b940dd06ab
    (K : ChainComplex (ModuleCat.{0} R) ℕ) (n : ℕ) (W : K.cycles n) (b : K.X (n + 1))
    (h : (K.iCycles n).hom W = (K.d (n + 1) n).hom b) :
    (K.homologyπ n).hom W = 0 := by sorry

alias «SphereOddDegree».«homologyπ_zero_of_iCycles_eq_d» := P2M_SphereOddDegree_homology__zero_of_iCycles_eq_d_d4b940dd06ab
