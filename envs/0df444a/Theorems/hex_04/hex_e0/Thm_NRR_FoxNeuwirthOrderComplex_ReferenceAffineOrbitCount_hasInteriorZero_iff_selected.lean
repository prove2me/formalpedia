-- Prove2me | Theorems.hex_04.hex_e0.Thm_NRR_FoxNeuwirthOrderComplex_ReferenceAffineOrbitCount_hasInteriorZero_iff_selected
-- name    : NRR.FoxNeuwirthOrderComplex.ReferenceAffineOrbitCount.hasInteriorZero_iff_selected
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:07:06.348063+00:00
-- url     : https://prove2.me/theorems/04e07474-fcc7-5816-92a4-3d1b2810081a
-- title:
--   Reference Affine Orbit Count: has Interior Zero iff selected
-- statement:
--   Relative-interior zero characterization for an arbitrary maximal simplex.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/ReferenceAffineOrbitCount.lean#L1412-L1417
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/ReferenceAffineOrbitCount.lean#L1412-L1417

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

theorem NRR.FoxNeuwirthOrderComplex.ReferenceAffineOrbitCount.hasInteriorZero_iff_selected
    (hp : Nat.Prime p) (s : Simplex p (p - 1)) :
    (referenceMap hp).HasInteriorZero s ↔ IsSelected hp s := by sorry
