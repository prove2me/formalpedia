-- Prove2me | solution 2 for NRR.FoxNeuwirth.coordinateMean_weights
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:10:08.19332+00:00
-- url     : https://prove2.me/submissions/4354839b-fe56-4e48-985b-deb02d6c6d2e

import Mathlib.GroupTheory.SpecificGroups.Alternating
import Definitions.hex_48.hex_49.Def_NRR_PrimePolyhedron_FoxNeuwirth_TopCellModel
import Definitions.hex_7e.hex_37.Def_NRR_PrimePolyhedron_FoxNeuwirth_ReferenceZero
set_option autoImplicit true
open NRR
open scoped BigOperators
variable {p : Nat}
open NRR.FoxNeuwirth
theorem solution
    (hp : Nat.Prime p) (w : FoxNeuwirthWeights p) :
    coordinateMean hp.pos w.1 = 1 / (p : Real) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
