-- Prove2me | Theorems.hex_43.hex_23.Thm_NRR_FoxNeuwirthOrderComplex_ReferenceAffineOrbitCount_top_weight_pos_of_zero
-- name    : NRR.FoxNeuwirthOrderComplex.ReferenceAffineOrbitCount.top_weight_pos_of_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:03:23.080029+00:00
-- url     : https://prove2.me/theorems/4323c83c-1338-563c-865d-1fb197889f61
-- title:
--   Reference Affine Orbit Count: top weight pos of zero
-- statement:
--   Any barycentric zero of the perturbed reference map has positive coefficient at the final
--   top-cell vertex.  If that coefficient vanished, the invertible block-vertex matrix would force all
--   earlier coefficients to vanish as well, contradicting that barycentric coordinates sum to one.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/ReferenceAffineOrbitCount.lean#L969-L1022
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/ReferenceAffineOrbitCount.lean#L969-L1022

import Mathlib.GroupTheory.Index
import Mathlib.Topology.Algebra.Order.Support
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Definitions.hex_c8.hex_20.Def_NRR_PrimePolyhedron_FoxNeuwirth_PrimeOrbitCycle
import Definitions.hex_7e.hex_37.Def_NRR_PrimePolyhedron_FoxNeuwirth_ReferenceZero
import Definitions.hex_66.hex_51.Def_NRR_PrimePolyhedron_FoxNeuwirth_ReferenceAffineOrbitCount
set_option autoImplicit true
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unusedVariables false
open NRR
open scoped BigOperators Matrix
variable {p : Nat}
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.ReferenceAffineOrbitCount
open MaximalFlagCode TopFlagSubdivision PrimeOrbitCycle

theorem NRR.FoxNeuwirthOrderComplex.ReferenceAffineOrbitCount.top_weight_pos_of_zero
    (hp : Nat.Prime p) (z : Code p) (w : StandardSimplex (p - 1))
    (hzero : ∀ r, (referenceMap hp).value (toSimplex hp z) w r = 0) :
    0 < w (Fin.last (p - 1)) := by sorry
