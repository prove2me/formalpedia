-- Prove2me | Theorems.hex_11.hex_a9.Thm_NRR_AAK_simplestRoute_referenceAffineCount_complete
-- name    : NRR.AAK.simplestRoute_referenceAffineCount_complete
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:07:07.131228+00:00
-- url     : https://prove2.me/theorems/11a9a240-49f4-50a6-9c7e-999184c416a1
-- title:
--   AAK: simplest Route reference Affine Count complete
-- statement:
--   Step S5: the prime-orbit cycle carries an explicit regular affine reference map with nonzero
--   signed orbit count.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/ReferenceAffineOrbitCount.lean#L1803-L1806
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/ReferenceAffineOrbitCount.lean#L1803-L1806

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
open NRR.AAK

theorem NRR.AAK.simplestRoute_referenceAffineCount_complete :
    ∀ {p : Nat} (hp : Nat.Prime p),
      Nonempty (FiniteOrbitZeroCountModel hp) := by sorry
