-- Prove2me | Theorems.hex_1f.hex_fe.Thm_NRR_FoxNeuwirthOrderComplex_RelativeSubdivisionCylinderCombinatorics_Oriented_coefficientInt_side
-- name    : NRR.FoxNeuwirthOrderComplex.RelativeSubdivisionCylinderCombinatorics.Oriented.coefficientInt_side
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:22:08.657369+00:00
-- url     : https://prove2.me/theorems/1ffe80f5-d2f1-46d6-a1e4-6e862a9acc8e
-- title:
--   Oriented: coefficient Int side
-- statement:
--   The Oriented construction uses the coefficient Int side property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RelativeSubdivisionCylinderCombinatorics.lean#L598-L601
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RelativeSubdivisionCylinderCombinatorics.lean#L598-L601

import Definitions.hex_5b.hex_4f.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionHomotopyOperator
import Definitions.hex_58.hex_33.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionDiameter
import Definitions.hex_a9.hex_3d.Def_NRR_PrimePolyhedron_FoxNeuwirth_AffineSubdivisionDeterminant
import Definitions.hex_af.hex_24.Def_NRR_PrimePolyhedron_FoxNeuwirth_RelativeSubdivisionCylinderCombinatorics
set_option autoImplicit true
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unusedVariables false
open NRR
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.RelativeSubdivisionCylinderCombinatorics
open scoped BigOperators
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
open NRR.FoxNeuwirthOrderComplex.RelativeSubdivisionCylinderCombinatorics.Oriented
open SphereOddDegree.AffineBarycentricSubdivision

theorem NRR.FoxNeuwirthOrderComplex.RelativeSubdivisionCylinderCombinatorics.Oriented.coefficientInt_side
    (d : Nat) (k : Fin (d + 2)) (q : Cell d) :
    coefficientInt (d + 1) (sideCell d k q) =
      -((-1 : Int) ^ k.1) * coefficientInt d q := by sorry

attribute [defeq] NRR.FoxNeuwirthOrderComplex.RelativeSubdivisionCylinderCombinatorics.Oriented.coefficientInt_side
