-- Prove2me | solution 1 for NRR.FoxNeuwirthOrderComplex.properFace_trans
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:24:39.671153+00:00
-- url     : https://prove2.me/submissions/a3f43840-8716-40ed-bfb0-0d24b0c992cf

import Definitions.hex_1a.hex_d8.Def_NRR_PrimePolyhedron_FoxNeuwirth_Orientation
import Definitions.hex_5d.hex_d8.Def_NRR_PrimePolyhedron_FoxNeuwirth_OrderComplex
import Theorems.hex_cd.hex_4f.Thm_NRR_BarredPermutation_isFace_trans


set_option autoImplicit true
open NRR
variable {p d m l : Nat}
open NRR.FoxNeuwirthOrderComplex
noncomputable section
namespace NRR.FoxNeuwirthOrderComplex
theorem _root_.solution
    {a b c : BarredPermutation p}
    (hab : ProperFace a b) (hbc : ProperFace b c) :
    ProperFace a c :=
  ⟨BarredPermutation.isFace_trans hab.1 hbc.1, lt_trans hab.2 hbc.2⟩
end NRR.FoxNeuwirthOrderComplex
