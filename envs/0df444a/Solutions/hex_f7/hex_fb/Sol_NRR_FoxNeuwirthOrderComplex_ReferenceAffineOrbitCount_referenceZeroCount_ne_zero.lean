-- Prove2me | solution 1 for NRR.FoxNeuwirthOrderComplex.ReferenceAffineOrbitCount.referenceZeroCount_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:03:41.181508+00:00
-- url     : https://prove2.me/submissions/8b2ae5c3-c06f-4ad5-8ea8-056e2f92de43

import Mathlib.GroupTheory.Index
import Mathlib.Topology.Algebra.Order.Support
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Definitions.hex_c8.hex_20.Def_NRR_PrimePolyhedron_FoxNeuwirth_PrimeOrbitCycle
import Definitions.hex_7e.hex_37.Def_NRR_PrimePolyhedron_FoxNeuwirth_ReferenceZero
import Definitions.hex_66.hex_51.Def_NRR_PrimePolyhedron_FoxNeuwirth_ReferenceAffineOrbitCount
import Theorems.hex_86.hex_8b.Thm_NRR_FoxNeuwirth_referenceSignedOrbitCount_ne_zero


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
namespace NRR.FoxNeuwirthOrderComplex.ReferenceAffineOrbitCount
theorem _root_.solution
    (hp : Nat.Prime p) :
    (PrimeOrbitCycle.orbitCycle hp).zeroCount (referenceIndex hp) ≠ 0 := by
  rw [referenceZeroCount_eq hp]
  exact FoxNeuwirth.referenceSignedOrbitCount_ne_zero hp
end NRR.FoxNeuwirthOrderComplex.ReferenceAffineOrbitCount
