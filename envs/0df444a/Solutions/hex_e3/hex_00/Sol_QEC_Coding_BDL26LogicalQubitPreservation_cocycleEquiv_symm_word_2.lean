-- Prove2me | solution 2 for QEC.Coding.BDL26LogicalQubitPreservation.cocycleEquiv_symm_word
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:04:44.115579+00:00
-- url     : https://prove2.me/submissions/53316a1c-4cc5-48e0-8f78-9e4bc106f94a

import Definitions.hex_32.hex_07.Def_QEC_Coding_FiniteAlternatingConstruction_CSSHamiltonian_LogicalDimension
import Definitions.hex_37.hex_42.Def_QEC_Coding_FiniteAlternatingConstruction_LogicalQubitPreservation
import Theorems.hex_4d.hex_a2.Thm_QEC_Locality_NoEdgeBetween_symm

set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.BDL26LogicalQubitPreservation
open BDL26FiniteTannerSquare BDL26DecodingGraph BDL26IndexedDecoder
open BDL26RZMap1CoordinateBridge MultiscaleDecoder
open scoped Classical
theorem solution (S : OddScale) (n : Nat)
    (w : BDL26FiniteCohomology.Cocycle S n) :
    ((cocycleEquiv S n).symm w).1 = w.1 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
