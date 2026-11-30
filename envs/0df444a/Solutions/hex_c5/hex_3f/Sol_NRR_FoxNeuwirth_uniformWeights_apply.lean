-- Prove2me | solution 1 for NRR.FoxNeuwirth.uniformWeights_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:20:53.49113+00:00
-- url     : https://prove2.me/submissions/9f9694e7-39be-49c5-a23f-34b1a9597aa1

import Mathlib.GroupTheory.SpecificGroups.Alternating
import Definitions.hex_48.hex_49.Def_NRR_PrimePolyhedron_FoxNeuwirth_TopCellModel
import Definitions.hex_7e.hex_37.Def_NRR_PrimePolyhedron_FoxNeuwirth_ReferenceZero

set_option autoImplicit true
open NRR
open scoped BigOperators
variable {p : Nat}
open NRR.FoxNeuwirth
namespace NRR.FoxNeuwirth
theorem _root_.solution
    (hp : Nat.Prime p) (i : Fin p) :
    uniformWeights hp i = 1 / (p : Real) :=
  rfl
end NRR.FoxNeuwirth
