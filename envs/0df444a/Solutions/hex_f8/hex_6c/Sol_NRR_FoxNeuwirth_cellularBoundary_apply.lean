-- Prove2me | solution 1 for NRR.FoxNeuwirth.cellularBoundary_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:11:02.733287+00:00
-- url     : https://prove2.me/submissions/a590c828-f47e-455c-8b0b-e4fc0f75aad3

import Definitions.hex_1a.hex_d8.Def_NRR_PrimePolyhedron_FoxNeuwirth_Orientation
import Definitions.hex_95.hex_b1.Def_NRR_PrimePolyhedron_FoxNeuwirth_OrientedBoundary

set_option autoImplicit true
open NRR
variable {p : Nat}
open NRR.FoxNeuwirth
noncomputable section
namespace NRR.FoxNeuwirth
theorem _root_.solution
    (a b : BarredPermutation p) :
    cellularBoundary b a = signedIncidence a b :=
  rfl
end NRR.FoxNeuwirth
