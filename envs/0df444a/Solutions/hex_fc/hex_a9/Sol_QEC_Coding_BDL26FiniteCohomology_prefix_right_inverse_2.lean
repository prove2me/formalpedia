-- Prove2me | solution 2 for QEC.Coding.BDL26FiniteCohomology.prefix_right_inverse
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:04:40.772938+00:00
-- url     : https://prove2.me/submissions/6ba3f840-1dea-4dc5-8399-29a2e86a0775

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
theorem solution (S : OddScale) (n : Nat) (v : H1 S n) :
    prefixEquiv S n ((prefixEquiv S n).symm v) = v := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
