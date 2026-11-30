-- Prove2me | Theorems.hex_42.hex_3d.Thm_ThreeSum_ReportingHostSuffix_leafWeight_abs_le
-- name    : ThreeSum.ReportingHostSuffix.leafWeight_abs_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-03T11:20:12.697654+00:00
-- url     : https://prove2.me/theorems/423d5ef1-8879-434c-9648-667957398bf9
-- title:
--   Reporting Host Suffix: leaf Weight abs le
-- statement:
--   The Reporting Host Suffix construction uses the leaf Weight abs le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSum/ReportingHostSuffix.lean#L90-L97
-- source:
--   https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSum/ReportingHostSuffix.lean#L90-L97

import Definitions.hex_ce.hex_5c.Def_Submission_ThreeSum_LightBlockBoxes
import Definitions.hex_29.hex_0a.Def_Submission_ThreeSum_ReportingHostSuffix
set_option autoImplicit false
open ThreeSum ThreeSum.ReportingHostSuffix
open Finset ThreeSum.SubsetAddress BlockIndexedQuery BlockRows BlockIndex BlockForced
open GlobalEncoding LocalCoverBounds StoredReporting LightBlockQuery
open scoped BigOperators

theorem ThreeSum.ReportingHostSuffix.leafWeight_abs_le {W V offset sourceCut stage B D : ℕ} (hfit : offset+V ≤ W)
    (f g : Finset (Fin W) → ℤ) (preL preR : Finset (Fin W)) (S : Finset (Fin V))
    (hstage : stage ≤ W) (hL : (preL ∪ liftSet hfit S).card ≤ sourceCut)
    (hR : (preR ∪ liftSet hfit S).card ≤ sourceCut)
    (hf : ∀ T, T.card ≤ sourceCut → |f T| ≤ B)
    (hg : ∀ T, T.card ≤ sourceCut → |g T| ≤ D) :
    |leafWeight hfit f g stage preL preR S| ≤ (((2^stage*B)*(2^stage*D) : ℕ) : ℤ) := by sorry
