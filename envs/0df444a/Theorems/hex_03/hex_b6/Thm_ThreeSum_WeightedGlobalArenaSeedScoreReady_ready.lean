-- Prove2me | Theorems.hex_03.hex_b6.Thm_ThreeSum_WeightedGlobalArenaSeedScoreReady_ready
-- name    : ThreeSum.WeightedGlobalArenaSeedScoreReady.ready
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-03T21:19:52.530593+00:00
-- url     : https://prove2.me/theorems/03b6f84c-68b3-44c9-a06f-54099c530680
-- title:
--   Weighted Global Arena Seed Score Ready: ready
-- statement:
--   Actual primitive guards and the canonical tensor constructor close the
--   entire SeedScore factory, including all nine real kernel calls.
--
--   Source: https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/Weighted/Global/TernaryArenaSeedScoreReady.lean#L208-L281
-- source:
--   https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/Weighted/Global/TernaryArenaSeedScoreReady.lean#L208-L281

import Definitions.hex_36.hex_49.Def_Submission_Weighted_GlobalBank
import Definitions.hex_c6.hex_1c.Def_Submission_Weighted_Global_TernaryArenaSeedCandidate
import Definitions.hex_41.hex_cb.Def_Submission_Weighted_Global_TernaryArenaTensorReady
import Definitions.hex_9b.hex_63.Def_Submission_Weighted_Global_TernaryArenaSeedScoreReady
import Theorems.hex_35.hex_01.Thm_ThreeSum_LightTernaryQueryPlan_ready
import Theorems.hex_06.hex_6e.Thm_ThreeSum_LightWeightedQueryPlan_ready
import Theorems.hex_1b.hex_8b.Thm_ThreeSum_WeightedGlobalArenaCountReady_ready
import Theorems.hex_66.hex_35.Thm_ThreeSum_WeightedGlobalArenaSourceCountSeed_seed
import Theorems.hex_f1.hex_4a.Thm_ThreeSum_WeightedGlobalArenaSourceSeed_seed
import Theorems.hex_a0.hex_cf.Thm_ThreeSum_WeightedGlobalArenaTensorReady_ready

set_option autoImplicit false
noncomputable section
open ThreeSum ThreeSum.WeightedGlobalArenaSeedScoreReady
open Light TernaryJointType WeightedGlobalLocalParameters WeightedGlobalCoverGoodMaps
open WeightedGlobalArenaSourceSetup WeightedGlobalNativeCompleteFrontend WeightedGlobalArenaLayout
open LightWeightedGlobalSeedScoreFactory WeightedGlobalArenaSeedCandidate
variable {p m F r : ℕ} [Fact p.Prime]
set_option maxHeartbeats 8000000
set_option maxRecDepth 24000

theorem ThreeSum.WeightedGlobalArenaSeedScoreReady.ready {lim : Limits} {depth K U seed V : ℕ}
    (maps : Fin F→Weight m p) (τ cap : ℕ) (Q : WeightedGlobalGoodOutputCatalog.Output m)
    (I : Input) (A : Inputs) (D : Data (config p r I A seed))
    (μ : ℕ→ℤ) (L R : ℕ→ℕ→ℤ)
    (P : AppendGuard (config p r I A seed) D lim depth μ)
    (Gspan : SpanGuard (config p r I A seed) D lim μ)
    (Gwanted : WantedGuard (config p r I A seed) D lim depth (4^fixedLength m) F
      (F*WeightedGlobalGoodOutputCatalog.cap m p τ) V (WeightedGlobalGoodOutputCatalog.raws maps τ)
      (WeightedGlobalGoodOutputCatalog.wordCodes maps τ) (WeightedGlobalGoodOutputCatalog.mapCodes maps τ) μ)
    (Gcollision : CollisionGuard (config p r I A seed) D lim (4^fixedLength m) F
      (WeightedGlobalGoodOutputCatalog.raws maps τ) (WeightedGlobalGoodOutputCatalog.wordCodes maps τ)
      (WeightedGlobalGoodOutputCatalog.mapCodes maps τ))
    (G : TensorGuard (lim := lim) (depth := depth) (K := K) (U := U) maps τ cap Q I A D μ L R)
    (hseed : seed<I.capacity) :
    LightWeightedGlobalSeedScoreFactory.Ready (config p r I A seed) D lim depth
      (4^fixedLength m) F (F*WeightedGlobalGoodOutputCatalog.cap m p τ) V K (N m r) U
      (setup (r := r) maps τ cap Q (sourceInput I A seed D)) L R
      (WeightedGlobalNativeMomentBounds.scoreBound (setup (r := r) maps τ cap Q (sourceInput I A seed D)))
      (WeightedGlobalGoodOutputCatalog.raws maps τ) (WeightedGlobalGoodOutputCatalog.wordCodes maps τ)
      (WeightedGlobalGoodOutputCatalog.mapCodes maps τ) μ := by sorry
