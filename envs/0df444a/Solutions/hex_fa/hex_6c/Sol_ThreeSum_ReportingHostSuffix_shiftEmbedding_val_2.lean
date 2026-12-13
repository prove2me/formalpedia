-- Prove2me | solution 2 for ThreeSum.ReportingHostSuffix.shiftEmbedding_val
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:22:10.793379+00:00
-- url     : https://prove2.me/submissions/16a9a8c4-aa5b-4013-8d13-60d7bec8e01c

import Mathlib
import Definitions.hex_ce.hex_5c.Def_Submission_ThreeSum_LightBlockBoxes
import Definitions.hex_29.hex_0a.Def_Submission_ThreeSum_ReportingHostSuffix
set_option autoImplicit false
open ThreeSum ThreeSum.ReportingHostSuffix
open Finset ThreeSum.SubsetAddress BlockIndexedQuery BlockRows BlockIndex BlockForced
open GlobalEncoding LocalCoverBounds StoredReporting LightBlockQuery
open scoped BigOperators
theorem solution {W V offset : ℕ} (hfit : offset+V ≤ W) (i : Fin V) :
    (shiftEmbedding offset hfit i).val = offset+i.val := by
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
  | (try unfold shiftEmbedding; try unfold offset; try unfold val; first | rfl | simp_all | ring | omega | grind | aesop)
