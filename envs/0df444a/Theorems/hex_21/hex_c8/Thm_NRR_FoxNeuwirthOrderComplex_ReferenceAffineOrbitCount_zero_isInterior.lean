-- Prove2me | Theorems.hex_21.hex_c8.Thm_NRR_FoxNeuwirthOrderComplex_ReferenceAffineOrbitCount_zero_isInterior
-- name    : NRR.FoxNeuwirthOrderComplex.ReferenceAffineOrbitCount.zero_isInterior
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:03:16.269804+00:00
-- url     : https://prove2.me/theorems/21c8e19a-97a7-5e73-8f47-ab5a94d75685
-- title:
--   Reference Affine Orbit Count: zero is Interior
-- statement:
--   Every barycentric zero on an arbitrary maximal simplex is interior.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/ReferenceAffineOrbitCount.lean#L1403-L1409
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/ReferenceAffineOrbitCount.lean#L1403-L1409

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

theorem NRR.FoxNeuwirthOrderComplex.ReferenceAffineOrbitCount.zero_isInterior
    (hp : Nat.Prime p) (s : Simplex p (p - 1))
    (w : StandardSimplex (p - 1))
    (hzero : ∀ r, (referenceMap hp).value s w r = 0) :
    StandardSimplex.IsInterior w := by sorry
