-- Prove2me | solution 2 for NRR.FoxNeuwirthOrderComplex.Simplex.restrict_id
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:05:46.559882+00:00
-- url     : https://prove2.me/submissions/989b428a-a0c4-481a-9ffb-a40ddaa27fa5

import Definitions.hex_1a.hex_d8.Def_NRR_PrimePolyhedron_FoxNeuwirth_Orientation
import Definitions.hex_5d.hex_d8.Def_NRR_PrimePolyhedron_FoxNeuwirth_OrderComplex
set_option autoImplicit true
open NRR
variable {p d m l : Nat}
open NRR.FoxNeuwirthOrderComplex
noncomputable section
open NRR.FoxNeuwirthOrderComplex.Simplex
theorem solution (s : Simplex p d) :
    s.restrict (FaceMap.id d) = s := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
