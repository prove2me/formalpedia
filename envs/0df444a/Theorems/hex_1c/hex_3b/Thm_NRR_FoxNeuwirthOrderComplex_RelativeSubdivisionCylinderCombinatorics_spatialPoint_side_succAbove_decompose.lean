-- Prove2me | Theorems.hex_1c.hex_3b.Thm_NRR_FoxNeuwirthOrderComplex_RelativeSubdivisionCylinderCombinatorics_spatialPoint_side_succAbove_decompose
-- name    : NRR.FoxNeuwirthOrderComplex.RelativeSubdivisionCylinderCombinatorics.spatialPoint_side_succAbove_decompose
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:23:08.603561+00:00
-- url     : https://prove2.me/theorems/1c3bf64f-ab7d-5658-bb29-d041414faa09
-- title:
--   Relative Subdivision Cylinder Combinatorics: spatial Point side succ Above decompose
-- statement:
--   The Relative Subdivision Cylinder Combinatorics construction uses the spatial Point side succ Above decompose property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RelativeSubdivisionCylinderCombinatorics.lean#L461-L476
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RelativeSubdivisionCylinderCombinatorics.lean#L461-L476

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

theorem NRR.FoxNeuwirthOrderComplex.RelativeSubdivisionCylinderCombinatorics.spatialPoint_side_succAbove_decompose
    (d : Nat) (k : Fin (d + 2)) (q : Cell d)
    (w : Delta (d + 2)) (hw : w 0 ≠ 1) (c : Fin (d + 1)) :
    spatialPoint (d + 1) (sideCell d k q) w (k.succAbove c) =
      w 0 * deltaBarycenter (d + 1) (k.succAbove c) +
        (1 - w 0) * spatialPoint d q (coneTail w) c := by sorry
