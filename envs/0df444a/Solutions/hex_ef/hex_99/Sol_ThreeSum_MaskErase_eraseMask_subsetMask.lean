-- Prove2me | solution 1 for ThreeSum.MaskErase.eraseMask_subsetMask
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T07:59:37.097007+00:00
-- url     : https://prove2.me/submissions/6ba0bf99-853e-46a3-b40f-64bf0f385464

import Definitions.hex_1c.hex_e0.Def_Submission_ThreeSum_SubsetAddress
import Definitions.hex_53.hex_65.Def_Submission_ThreeSum_MaskErase
import Definitions.hex_6c.hex_c1.Def_WeightedCache3SUM_Alias_c15dd3b5e05b2f5c
import Theorems.hex_64.hex_3c.Thm_ThreeSum_MaskErase_natPositions_erase
import Theorems.hex_fb.hex_4d.Thm_ThreeSum_SubsetAddress_natPositions_subset


set_option autoImplicit false
open ThreeSum ThreeSum.MaskErase
open Finset
open scoped BigOperators
open SubsetAddress
namespace ThreeSum.MaskErase
theorem _root_.solution {L : ℕ} (s : Finset (Fin L)) (a : Fin L) :
    eraseMask L a.val (subsetMask s) = subsetMask (s.erase a) := by
  rw [subsetMask, eraseMask_maskOf _ (natPositions_subset s),
    ← natPositions_erase, ← subsetMask]
end ThreeSum.MaskErase
