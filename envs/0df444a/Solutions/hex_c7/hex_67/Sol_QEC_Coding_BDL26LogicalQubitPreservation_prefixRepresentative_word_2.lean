-- Prove2me | solution 2 for QEC.Coding.BDL26LogicalQubitPreservation.prefixRepresentative_word
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:19:15.380591+00:00
-- url     : https://prove2.me/submissions/0c7c7bdc-d153-43a2-8733-a6983c1926f4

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
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
