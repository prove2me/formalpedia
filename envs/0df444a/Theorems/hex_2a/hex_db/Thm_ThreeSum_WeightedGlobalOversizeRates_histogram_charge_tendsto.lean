-- Prove2me | Theorems.hex_2a.hex_db.Thm_ThreeSum_WeightedGlobalOversizeRates_histogram_charge_tendsto
-- name    : ThreeSum.WeightedGlobalOversizeRates.histogram_charge_tendsto
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-03T12:59:21.975578+00:00
-- url     : https://prove2.me/theorems/2adbaafe-08cc-4e6c-98be-8893871c4228
-- title:
--   Weighted Global Oversize Rates: histogram charge tendsto
-- statement:
--   The Weighted Global Oversize Rates construction uses the histogram charge tendsto property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/Weighted/Global/TernaryOversizeRates.lean#L144-L150
-- source:
--   https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/Weighted/Global/TernaryOversizeRates.lean#L144-L150

import Definitions.hex_36.hex_49.Def_Submission_Weighted_GlobalBank
import Definitions.hex_d0.hex_06.Def_Submission_Weighted_Global_TernaryOversizePrime
import Definitions.hex_bf.hex_b2.Def_Submission_Weighted_Global_TernaryFiniteLedger
import Definitions.hex_fb.hex_e2.Def_Submission_Weighted_Global_TernaryOversizeRates
import Theorems.hex_5f.hex_5d.Thm_ThreeSum_WeightedGlobalFiniteLedger_histogram_charge_tendsto

set_option autoImplicit false
noncomputable section
open ThreeSum ThreeSum.WeightedGlobalOversizeRates
open Filter Real WeightedGlobalParameters WeightedGlobalEntropyRates WeightedGlobalCoverScale
open WeightedGlobalLocalParameters WeightedGlobalOversizePrime
open scoped Topology
set_option maxHeartbeats 1000000

theorem ThreeSum.WeightedGlobalOversizeRates.histogram_charge_tendsto {K : ℕ} (hK : 0 < K) :
    Tendsto (histogramCharge K) atTop (𝓝 (1+partitionEntropy/Hpi+10/K)) := by sorry
