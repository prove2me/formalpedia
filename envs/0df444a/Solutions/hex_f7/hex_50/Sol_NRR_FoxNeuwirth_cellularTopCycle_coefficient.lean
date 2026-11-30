-- Prove2me | solution 1 for NRR.FoxNeuwirth.cellularTopCycle_coefficient
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:29:55.658081+00:00
-- url     : https://prove2.me/submissions/02151ee9-ccca-426c-8681-03046c8d7714

import Definitions.hex_39.hex_39.Def_NRR_PrimePolyhedron_FoxNeuwirth_ModPOrbitCycle
import Definitions.hex_7e.hex_37.Def_NRR_PrimePolyhedron_FoxNeuwirth_ReferenceZero
import Definitions.hex_ff.hex_48.Def_NRR_PrimePolyhedron_FoxNeuwirth_CellularCycle

set_option autoImplicit true
open NRR
variable {p : Nat}
open NRR.FoxNeuwirth
namespace NRR.FoxNeuwirth
theorem _root_.solution
    (hp : Nat.Prime p) (c : BarredPermutation.TopCell p) :
    (cellularTopCycle hp).coefficient c =
      orientedTopCoefficient (c : BarredPermutation p) :=
  rfl
end NRR.FoxNeuwirth
