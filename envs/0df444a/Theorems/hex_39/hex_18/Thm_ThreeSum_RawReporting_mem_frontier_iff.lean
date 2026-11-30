-- Prove2me | Theorems.hex_39.hex_18.Thm_ThreeSum_RawReporting_mem_frontier_iff
-- name    : ThreeSum.RawReporting.mem_frontier_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-03T08:19:09.893871+00:00
-- url     : https://prove2.me/theorems/391889a2-5470-49ea-ab39-16a3a705c2f8
-- title:
--   Raw Reporting: mem frontier iff
-- statement:
--   The Raw Reporting construction uses the mem frontier iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSum/RawReporting.lean#L120-L133
-- source:
--   https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSum/RawReporting.lean#L120-L133

import Definitions.hex_ec.hex_6c.Def_Submission_ThreeSum_RawIncidences
import Definitions.hex_20.hex_3b.Def_Submission_ThreeSum_Reporting
import Mathlib.Combinatorics.Colex
import Mathlib.Data.Finset.Sort
import Definitions.hex_cb.hex_56.Def_Submission_ThreeSum_RawReporting
import Definitions.hex_b6.hex_f9.Def_WeightedCache3SUM_Alias_c2dccdb99e31a4aa

set_option autoImplicit false
open ThreeSum ThreeSum.RawReporting
set_option maxRecDepth 8000
open Finset
open scoped BigOperators
open GlobalEncoding LocalGraph LocalCoverBounds RawIncidences
variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
  [DecidableEq α] [DecidableEq β] [DecidableEq γ]

theorem ThreeSum.RawReporting.mem_frontier_iff {h J k : ℕ} (I : Finset (RawItem h J α β γ))
    (w : Wanted h J α) (hk : k ≤ J) (pre : List (Finset (Fin (512 * h)))) :
    pre ∈ frontier I w k ↔ ∃ r ∈ I, wantedOf r = w ∧ (word r).take k = pre := by sorry
