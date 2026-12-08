-- Prove2me | solution 2 for QEC.Coding.BDL26CanonicalHistoryMarks.localZCoordinate_owner
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T23:58:22.689519+00:00
-- url     : https://prove2.me/submissions/e2df0c66-62e8-431e-a3da-e319e56401d9

import Definitions.hex_65.hex_47.Def_QEC_Coding_FiniteAlternatingConstruction_OwnerIncidenceMasks_CanonicalHistoryMarks
import Definitions.hex_02.hex_0b.Def_QEC_Coding_FiniteAlternatingConstruction_OwnerIncidenceMasks_UniformWitness
import Definitions.hex_91.hex_0e.Def_QEC_Coding_FiniteAlternatingConstruction_OwnerIncidenceMasks_UniformRXTail_Input
import Definitions.hex_cd.hex_51.Def_QEC_Coding_FiniteAlternatingConstruction_OwnerIncidenceMasks_CanonicalHistoryMarks_Consistency
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.BDL26CanonicalHistoryMarks
open BDL26FiniteAlternatingCore BDL26FiniteTannerSquare BDL26DecodingGraph BDL26IndexedDecoder
open BDL26OwnerIncidenceMasks BDL26ReplacementSupport MultiscaleDecoder
open scoped Classical
theorem solution (S : OddScale) (n : Nat) (x : BaseX)
    (f : DoubleCylinderFace baseTannerSquarePresentation x S) :
    baseSyndromeOwner S n (localZCoordinate S n x f) = localZ S x f := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
