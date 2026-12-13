-- Prove2me | solution 2 for NRR.FoxNeuwirth.cellularBoundary_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:22:09.303341+00:00
-- url     : https://prove2.me/submissions/94c23269-165c-49a5-9169-da9487fe0e29

import Mathlib
import Definitions.hex_1a.hex_d8.Def_NRR_PrimePolyhedron_FoxNeuwirth_Orientation
import Definitions.hex_95.hex_b1.Def_NRR_PrimePolyhedron_FoxNeuwirth_OrientedBoundary
set_option autoImplicit true
open NRR
variable {p : Nat}
open NRR.FoxNeuwirth
noncomputable section
theorem solution
    (a b : BarredPermutation p) :
    cellularBoundary b a = signedIncidence a b := by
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
  | (try unfold cellularBoundary; try unfold signedIncidence; first | rfl | simp_all | ring | omega | grind | aesop)
