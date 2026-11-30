-- Prove2me | Theorems.hex_1f.hex_96.Thm_NRR_FoxNeuwirthOrderComplex_RelativeSubdivisionCylinderCombinatorics_chart_time_affine
-- name    : NRR.FoxNeuwirthOrderComplex.RelativeSubdivisionCylinderCombinatorics.chart_time_affine
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:20:50.044135+00:00
-- url     : https://prove2.me/theorems/1f96b571-d95e-53a8-a65c-a1cd30e70154
-- title:
--   Relative Subdivision Cylinder Combinatorics: chart time affine
-- statement:
--   The time coordinate is the barycentric interpolation of declared vertex times.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RelativeSubdivisionCylinderCombinatorics.lean#L207-L210
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RelativeSubdivisionCylinderCombinatorics.lean#L207-L210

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

theorem NRR.FoxNeuwirthOrderComplex.RelativeSubdivisionCylinderCombinatorics.chart_time_affine
    (d : Nat) (q : Cell d) (w : Delta (d + 1)) :
    (chart d q w).2.1 =
      ∑ i : Fin (d + 2), w i * (vertex d q i).2.1 := by sorry
