-- Prove2me | Theorems.hex_41.hex_5f.Thm_NRR_FoxNeuwirthOrderComplex_ReferenceAffineOrbitCount_zero_isInterior_toSimplex
-- name    : NRR.FoxNeuwirthOrderComplex.ReferenceAffineOrbitCount.zero_isInterior_toSimplex
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:03:16.410193+00:00
-- url     : https://prove2.me/theorems/415f2f7b-d498-54cd-bb1f-548c7d14ad4e
-- title:
--   Reference Affine Orbit Count: zero is Interior to Simplex
-- statement:
--   The Reference Affine Orbit Count construction uses the zero is Interior to Simplex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/ReferenceAffineOrbitCount.lean#L1383-L1400
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/ReferenceAffineOrbitCount.lean#L1383-L1400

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

theorem NRR.FoxNeuwirthOrderComplex.ReferenceAffineOrbitCount.zero_isInterior_toSimplex
    (hp : Nat.Prime p) (z : Code p) (w : StandardSimplex (p - 1))
    (hzero : ∀ r, (referenceMap hp).value (toSimplex hp z) w r = 0) :
    StandardSimplex.IsInterior w := by sorry
