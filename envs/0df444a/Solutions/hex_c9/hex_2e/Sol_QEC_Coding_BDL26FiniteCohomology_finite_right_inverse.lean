-- Prove2me | solution 1 for QEC.Coding.BDL26FiniteCohomology.finite_right_inverse
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-10T05:48:06.841221+00:00
-- url     : https://prove2.me/submissions/f6711286-9b1b-4770-8cf6-e84db0bcadc5

import Definitions.hex_cb.hex_58.Def_QEC_Coding_FiniteAlternatingConstruction_SeedCohomology
import Definitions.hex_47.hex_f4.Def_QEC_Coding_FiniteAlternatingConstruction_RXCohomology
import Definitions.hex_d8.hex_a0.Def_QEC_Coding_FiniteAlternatingConstruction_RZCohomology
import Definitions.hex_1b.hex_f2.Def_QEC_Coding_FiniteAlternatingConstruction_FiniteCohomology
import Theorems.hex_4d.hex_a2.Thm_QEC_Locality_NoEdgeBetween_symm


set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.BDL26FiniteCohomology
open BDL26FiniteTannerSquare BDL26DecodingGraph BDL26AlternatingCochain
open BDL26ReplacementCochainMaps BDL26RZMap1CoordinateBridge
open BDL26IndexedDecoder MultiscaleDecoder
open scoped Classical
namespace QEC.Coding.BDL26FiniteCohomology
theorem _root_.solution (S : OddScale) (n : Nat) (c : Field) :
    finiteH1Equiv S n ((finiteH1Equiv S n).symm c) = c := (finiteH1Equiv S n).apply_symm_apply c
end QEC.Coding.BDL26FiniteCohomology
