-- Prove2me | solution 3 for NRR.FoxNeuwirthOrderComplex.Simplex.restrict_id
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:14:34.741077+00:00
-- url     : https://prove2.me/submissions/f6d827a9-370f-45b1-bc5a-ae1658441b3d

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
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold s.restrict; try unfold FaceMap.id; first | rfl | simp_all | ring | omega | grind | aesop)
