-- Prove2me | Theorems.hex_1b.hex_78.Thm_NRR_FoxNeuwirthOrderComplex_RelativeSubdivisionCylinderCombinatorics_vertex_eq_lowerBoundaryVertex_of_time_eq_zero
-- name    : NRR.FoxNeuwirthOrderComplex.RelativeSubdivisionCylinderCombinatorics.vertex_eq_lowerBoundaryVertex_of_time_eq_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:20:49.3228+00:00
-- url     : https://prove2.me/theorems/1b784889-ab9c-5f87-ac30-dc3a06f70dd9
-- title:
--   Relative Subdivision Cylinder Combinatorics: vertex eq lower Boundary Vertex of time eq zero
-- statement:
--   The Relative Subdivision Cylinder Combinatorics construction uses the vertex eq lower Boundary Vertex of time eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RelativeSubdivisionCylinderCombinatorics.lean#L725-L741
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RelativeSubdivisionCylinderCombinatorics.lean#L725-L741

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
open NRR NRR.FoxNeuwirthOrderComplex NRR.FoxNeuwirthOrderComplex.RelativeSubdivisionCylinderCombinatorics

theorem NRR.FoxNeuwirthOrderComplex.RelativeSubdivisionCylinderCombinatorics.vertex_eq_lowerBoundaryVertex_of_time_eq_zero :
    ∀ (d : Nat) (q : Cell d) (i : Fin (d + 2)),
      (vertex d q i).2.1 = 0 →
        ∃ j : Fin (d + 1), vertex d q i = lowerBoundaryVertex d j := by sorry
