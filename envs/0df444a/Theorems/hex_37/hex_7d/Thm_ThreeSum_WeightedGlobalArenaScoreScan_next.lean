-- Prove2me | Theorems.hex_37.hex_7d.Thm_ThreeSum_WeightedGlobalArenaScoreScan_next
-- name    : ThreeSum.WeightedGlobalArenaScoreScan.next
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-03T21:17:30.730593+00:00
-- url     : https://prove2.me/theorems/377d70cf-9e7d-42b6-8b61-4d75bfe54e16
-- title:
--   Weighted Global Arena Score Scan: next
-- statement:
--   A checked candidate preserves every previously collected score and
--   every immutable arena input, and writes the four new scores exactly.
--
--   Source: https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/Weighted/Global/TernaryArenaScoreScan.lean#L148-L175
-- source:
--   https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/Weighted/Global/TernaryArenaScoreScan.lean#L148-L175

import Definitions.hex_36.hex_49.Def_Submission_Weighted_GlobalBank
import Definitions.hex_c6.hex_1c.Def_Submission_Weighted_Global_TernaryArenaSeedCandidate
import Definitions.hex_a4.hex_2b.Def_Submission_Weighted_Global_TernaryArenaScoreScan
import Theorems.hex_49.hex_5f.Thm_Light_Ends_next
import Theorems.hex_5a.hex_2a.Thm_ThreeSum_LightTernaryEulerMemo_Ready_next
import Theorems.hex_7d.hex_6e.Thm_ThreeSum_LightTernaryEulerScan_Stored_next

set_option autoImplicit false
noncomputable section
open ThreeSum ThreeSum.WeightedGlobalArenaScoreScan
open LightWeightedGlobalControllerFactory LightWeightedGlobalSeedScoreFactory
open WeightedGlobalArenaLayout WeightedGlobalArenaSourceSetup WeightedGlobalArenaSeedCandidate
set_option maxHeartbeats 2000000
variable {p r : ℕ} [Fact p.Prime]

theorem ThreeSum.WeightedGlobalArenaScoreScan.next {I : Input} {A : Inputs} {D : Family (config p r I A 0)}
    {K i : ℕ} {μ ν ξ : ℕ→ℤ} (hcapacity : 106 ≤ I.capacity) (hi : i < I.capacity)
    (h : Invariant I (values D K) μ i ν) (done : (D.candidate i).Done K ν ξ) :
    Invariant I (values D K) μ (i+1) ξ := by sorry
