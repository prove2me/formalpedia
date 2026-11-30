-- Prove2me | Theorems.hex_1a.hex_fa.Thm_NRR_FoxNeuwirthOrderComplex_RelativeSubdivisionCylinderCombinatorics_chart_side_injective
-- name    : NRR.FoxNeuwirthOrderComplex.RelativeSubdivisionCylinderCombinatorics.chart_side_injective
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:23:30.893727+00:00
-- url     : https://prove2.me/theorems/1afa13b4-c99a-500c-9edd-04f71ce10ba7
-- title:
--   Relative Subdivision Cylinder Combinatorics: chart side injective
-- statement:
--   The Relative Subdivision Cylinder Combinatorics construction uses the chart side injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RelativeSubdivisionCylinderCombinatorics.lean#L493-L548
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RelativeSubdivisionCylinderCombinatorics.lean#L493-L548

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

theorem NRR.FoxNeuwirthOrderComplex.RelativeSubdivisionCylinderCombinatorics.chart_side_injective
    (d : Nat) (k : Fin (d + 2)) (q : Cell d)
    (hq : Function.Injective (chart d q)) :
    Function.Injective (chart (d + 1) (sideCell d k q)) := by sorry
