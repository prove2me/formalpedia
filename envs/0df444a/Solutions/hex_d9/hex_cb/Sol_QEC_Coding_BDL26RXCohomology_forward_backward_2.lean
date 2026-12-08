-- Prove2me | solution 2 for QEC.Coding.BDL26RXCohomology.forward_backward
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T23:27:54.154389+00:00
-- url     : https://prove2.me/submissions/3abfa43a-02a8-4b8e-af74-cf66d7aac22a

import Definitions.hex_21.hex_c9.Def_QEC_Coding_FiniteAlternatingConstruction_RXCohomology_Geometry
import Definitions.hex_71.hex_99.Def_QEC_Coding_FiniteAlternatingConstruction_RXCohomology_Equivalence
import Theorems.hex_4d.hex_a2.Thm_QEC_Locality_NoEdgeBetween_symm

set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.BDL26RXCohomology
open BDL26FiniteTannerSquare BDL26TannerLocalRegularity BDL26RXLocalReplacement
open BDL26ReplacementCochainMaps BDL26RXDecoderAdapter BDL26ReplacementSupport
open BDL26RZMap1CoordinateBridge
open MultiscaleDecoder
open scoped Classical BigOperators
theorem solution (P : TannerSquarePresentation)
    (A : TannerSquareAdmissibleV4 P) (R : TannerSquareCellularRegular P)
    (S : OddScale) (w : H1 (rxReplacementPresentation P S)) :
    equiv P A R S ((equiv P A R S).symm w) = w := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
