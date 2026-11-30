-- Prove2me | Theorems.hex_37.hex_7f.Thm_ThreeSum_LightWeightedCountFrontend_weighted_count_spec
-- name    : ThreeSum.LightWeightedCountFrontend.weighted_count_spec
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-03T13:12:24.636447+00:00
-- url     : https://prove2.me/theorems/377f02e3-644a-4dbc-9912-b7ae35025777
-- title:
--   Light Weighted Count Frontend: weighted count spec
-- statement:
--   The actual output array is the factorial-scaled original additive count
--   when source histograms use their proved factorial weighting.
--
--   Source: https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/Weighted/CountFrontend.lean#L184-L202
-- source:
--   https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/Weighted/CountFrontend.lean#L184-L202

import Definitions.hex_65.hex_60.Def_Submission_ThreeSum_ReportingHostRelocation
import Definitions.hex_7e.hex_35.Def_Submission_Weighted_GroupBankResources
import Definitions.hex_3a.hex_e6.Def_Submission_Weighted_WantedRows
import Definitions.hex_f6.hex_2a.Def_Submission_Weighted_CountFrontend
import Theorems.hex_07.hex_9b.Thm_Light_MatAt_keep
import Theorems.hex_0a.hex_8f.Thm_Light_SegN_keep
import Theorems.hex_db.hex_8e.Thm_Light_Seg_keep
import Theorems.hex_e2.hex_a4.Thm_Light_VecAt_keep
import Theorems.hex_bd.hex_50.Thm_ThreeSum_LightWeightedWantedQuery_weighted_count_spec

set_option autoImplicit false
noncomputable section
open ThreeSum ThreeSum.LightWeightedCountFrontend
open Light ThreeSum.LightSubsetAddress ThreeSum.TernaryJointType ThreeSum.TernaryBank
open ThreeSum.WeightedBankEnumeration (cacheCost)
open ThreeSum.TernaryCodeSemantics ThreeSum.TernaryFrozenQueryStages ThreeSum.WeightedBankStageModel
open ThreeSum.LightWeightedNearPair ThreeSum.LightWeightedWantedRowDispatch ThreeSum.LightWeightedPreparedState
set_option maxHeartbeats 8000000
set_option maxRecDepth 18000

theorem ThreeSum.LightWeightedCountFrontend.weighted_count_spec {lim : Limits} {P : Program}
    {N a b pMain d t count dst keep : ℕ} (argv : List ℤ) (μ : ℕ→ℤ)
    (f g : ℕ→TritWord N→ℤ) (group : ℕ→ℕ) (Q : ℕ→TritWord N)
    (hf : ∀ j<count, ∀ A, f (group j) A≠0 → rank A=a)
    (hg : ∀ j<count, ∀ B, g (group j) B≠0 → rank B=b)
    (hQ : ∀ j<count, rank (Q j)=a+b)
    (h : Meets lim P pMain d argv μ t (fun _ ν => Kept μ ν keep ∧ ∀ j<count,
      ν (dst+j)=LightWeightedWantedRows.score
        (fun k A => ThreeSum.TernaryConvolution.factorial A*f k A)
        (fun k B => ThreeSum.TernaryConvolution.factorial B*g k B) group Q j)) :
    Meets lim P pMain d argv μ t (fun _ ν => Kept μ ν keep ∧ ∀ j<count,
      ν (dst+j)=ThreeSum.TernaryConvolution.factorial (Q j)*
        ThreeSum.TernaryConvolution.convolution (f (group j)) (g (group j)) (Q j)) := by sorry
