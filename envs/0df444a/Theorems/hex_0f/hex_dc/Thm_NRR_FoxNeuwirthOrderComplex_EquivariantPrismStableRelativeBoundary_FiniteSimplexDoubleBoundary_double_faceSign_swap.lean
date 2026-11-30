-- Prove2me | Theorems.hex_0f.hex_dc.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_FiniteSimplexDoubleBoundary_double_faceSign_swap
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.FiniteSimplexDoubleBoundary.double_faceSign_swap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:54:06.052817+00:00
-- url     : https://prove2.me/theorems/0fdc5a4e-b395-580a-a5d9-19e3e54d5d98
-- title:
--   Finite Simplex Double Boundary: double face Sign swap
-- statement:
--   The alternating signs of the two deletion orders are opposite.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/FiniteSimplexDoubleBoundary.lean#L147-L187
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/FiniteSimplexDoubleBoundary.lean#L147-L187

import Definitions.hex_11.hex_e1.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantPrismNonhorizontalCancellation
import Definitions.hex_8a.hex_3e.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricFiniteCancellation
import Definitions.hex_14.hex_9c.Def_NRR_PrimePolyhedron_FoxNeuwirth_FiniteSimplexDoubleBoundary
set_option autoImplicit true
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false
open NRR
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.FiniteSimplexDoubleBoundary
open scoped BigOperators
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
open EquivariantPrismNonhorizontalCancellation

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.FiniteSimplexDoubleBoundary.double_faceSign_swap
    {R : Type} [CommRing R]
    (n : Nat) (a b : Fin (n + 3)) (hab : a ≠ b) :
    SimplicialChain.faceSign a *
        SimplicialChain.faceSign (deletedIndex a b hab) =
      -(SimplicialChain.faceSign b *
        SimplicialChain.faceSign (deletedIndex b a hab.symm) : R) := by sorry
