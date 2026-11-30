-- Prove2me | solution 1 for ThreeSum.QueryCoordinates.decode_maskOf
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T09:05:40.80139+00:00
-- url     : https://prove2.me/submissions/002081db-331f-4a2b-9146-6d898d41c0d4

import Definitions.hex_4f.hex_c3.Def_Submission_ThreeSum_LightWeightedEnumeration
import Definitions.hex_78.hex_c5.Def_Submission_ThreeSum_MaskDifference
import Definitions.hex_c0.hex_68.Def_Submission_ThreeSum_MaskDecode
import Mathlib.Data.List.Sublists
import Mathlib.Algebra.BigOperators.Fin
import Definitions.hex_4c.hex_50.Def_Submission_ThreeSum_QueryCoordinates
import Theorems.hex_91.hex_0f.Thm_ThreeSum_MaskDecode_subsetMask_decode
import Theorems.hex_9b.hex_8a.Thm_ThreeSum_SubsetAddress_maskOf_injective
import Theorems.hex_da.hex_56.Thm_ThreeSum_SubsetAddress_maskOf_isMask


set_option autoImplicit false
open ThreeSum ThreeSum.QueryCoordinates
open Finset ThreeSum.SubsetAddress
open scoped BigOperators
namespace ThreeSum.QueryCoordinates
theorem _root_.solution {W : ℕ} {s : Finset ℕ} (hs : s ⊆ range W) :
    natPositions (MaskDecode.decode W (maskOf s)) = s := by
  apply maskOf_injective
  exact MaskDecode.subsetMask_decode (maskOf_isMask hs).1
end ThreeSum.QueryCoordinates
