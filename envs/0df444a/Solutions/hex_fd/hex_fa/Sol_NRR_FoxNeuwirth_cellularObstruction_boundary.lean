-- Prove2me | solution 1 for NRR.FoxNeuwirth.cellularObstruction_boundary
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:30:19.879955+00:00
-- url     : https://prove2.me/submissions/201bd2f1-7a7b-41b6-b88d-bddce45d56e1

import Definitions.hex_39.hex_39.Def_NRR_PrimePolyhedron_FoxNeuwirth_ModPOrbitCycle
import Definitions.hex_7e.hex_37.Def_NRR_PrimePolyhedron_FoxNeuwirth_ReferenceZero
import Definitions.hex_ff.hex_48.Def_NRR_PrimePolyhedron_FoxNeuwirth_CellularCycle

set_option autoImplicit true
open NRR
variable {p : Nat}
open NRR.FoxNeuwirth
namespace NRR.FoxNeuwirth
theorem _root_.solution
    (hp : Nat.Prime p) (a : BarredPermutation p)
    (s : (cellularObstruction hp).cycle.FacetOrbit) :
    (cellularObstruction hp).cycle.boundaryCoefficient a s = 0 :=
  (cellularObstruction hp).cycle.boundary_zero a s
end NRR.FoxNeuwirth
