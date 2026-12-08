-- Prove2me | solution 3 for QEC.Coding.BDL26LogicalQubitPreservation.prefixRepresentative_word
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T18:23:01.809695+00:00
-- url     : https://prove2.me/submissions/69e17efd-f015-4f21-b35a-00539e8f30c4

import Definitions.hex_32.hex_07.Def_QEC_Coding_FiniteAlternatingConstruction_CSSHamiltonian_LogicalDimension
import Definitions.hex_37.hex_42.Def_QEC_Coding_FiniteAlternatingConstruction_LogicalQubitPreservation
set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.BDL26LogicalQubitPreservation
open BDL26FiniteTannerSquare BDL26DecodingGraph BDL26IndexedDecoder
open BDL26RZMap1CoordinateBridge MultiscaleDecoder
open scoped Classical
theorem solution (S : OddScale) (n : Nat)
    (w : BDL26FiniteCohomology.Cocycle S 0) :
    (prefixRepresentative S n w).1 = BDL26AlternatingCochain.map1 S n w.1 := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold prefixRepresentative; try unfold BDL26AlternatingCochain.map1; first | rfl | ring | abel | norm_num | simp_all | grind)
