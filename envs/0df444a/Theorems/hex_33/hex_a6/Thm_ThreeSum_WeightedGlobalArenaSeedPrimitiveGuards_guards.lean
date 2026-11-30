-- Prove2me | Theorems.hex_33.hex_a6.Thm_ThreeSum_WeightedGlobalArenaSeedPrimitiveGuards_guards
-- name    : ThreeSum.WeightedGlobalArenaSeedPrimitiveGuards.guards
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-03T21:23:12.594235+00:00
-- url     : https://prove2.me/theorems/33a6efac-b25f-4c2e-85b8-80b1fbd87520
-- title:
--   Weighted Global Arena Seed Primitive Guards: guards
-- statement:
--   The Weighted Global Arena Seed Primitive Guards construction uses the guards property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/Weighted/Global/TernaryArenaSeedPrimitiveGuards.lean#L63-L205
-- source:
--   https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/Weighted/Global/TernaryArenaSeedPrimitiveGuards.lean#L63-L205

import Definitions.hex_36.hex_49.Def_Submission_Weighted_GlobalBank
import Definitions.hex_9b.hex_63.Def_Submission_Weighted_Global_TernaryArenaSeedScoreReady
import Definitions.hex_3e.hex_02.Def_Submission_Weighted_Global_TernaryArenaSeedPrimitiveGuards
import Theorems.hex_b0.hex_01.Thm_ThreeSum_TernarySourceExecutionFactory_Seed_finish
import Theorems.hex_66.hex_35.Thm_ThreeSum_WeightedGlobalArenaSourceCountSeed_seed
import Theorems.hex_f1.hex_4a.Thm_ThreeSum_WeightedGlobalArenaSourceSeed_seed
import Theorems.hex_4c.hex_c0.Thm_ThreeSum_WeightedSourceCountExecutionFactory_Seed_finish

set_option autoImplicit false
noncomputable section
open ThreeSum ThreeSum.WeightedGlobalArenaSeedPrimitiveGuards
open Light TernaryJointType WeightedGlobalLocalParameters WeightedGlobalCoverGoodMaps
open WeightedGlobalArenaSourceSetup WeightedGlobalNativeCompleteFrontend WeightedGlobalArenaLayout
open LightWeightedGlobalSeedScoreFactory WeightedGlobalArenaSeedCandidate
variable {p m F r : ℕ} [Fact p.Prime]
set_option maxHeartbeats 8000000

theorem ThreeSum.WeightedGlobalArenaSeedPrimitiveGuards.guards {lim : Limits} {depth seed positionCap : ℕ}
    (maps : Fin F→Weight m p) (τ : ℕ) (I : Input) (A : Inputs)
    (D : Data (config p r I A seed)) (μ : ℕ→ℤ)
    (M : Reads I A seed D μ positionCap) (hw : (lim.space : ℤ)≤lim.word)
    (hend : finish I.free I.capacity≤lim.space)
    (hnB : I.nB≤I.capacity) (hnC : I.nC≤I.capacity) (hnO : I.requesterCount≤I.capacity)
    (hJ : A.J+2≤I.capacity) (hspan : A.J*p^(r-1)≤I.capacity)
    (hhist : p^(r-1)*p≤I.capacity)
    (hwanted : 3*I.requesterCount*(F*WeightedGlobalGoodOutputCatalog.cap m p τ)^r≤I.capacity)
    (hdiv : Nat.log 2 (2*rawCap m p r+1)+2≤I.capacity)
    (hword : (word maps τ I A seed positionCap D : ℤ)≤lim.word)
    (hd : depth+r+6<lim.depth) (hF : 1<F) (hτ : 0<τ)
    (hraw : 1≤(WeightedGlobalGoodOutputCatalog.raws maps τ).length) :
    AppendGuard (config p r I A seed) D lim depth μ ∧
    SpanGuard (config p r I A seed) D lim μ ∧
    WantedGuard (config p r I A seed) D lim depth (4^fixedLength m) F
      (F*WeightedGlobalGoodOutputCatalog.cap m p τ) (rawCap m p r)
      (WeightedGlobalGoodOutputCatalog.raws maps τ) (WeightedGlobalGoodOutputCatalog.wordCodes maps τ)
      (WeightedGlobalGoodOutputCatalog.mapCodes maps τ) μ ∧
    CollisionGuard (config p r I A seed) D lim (4^fixedLength m) F
      (WeightedGlobalGoodOutputCatalog.raws maps τ) (WeightedGlobalGoodOutputCatalog.wordCodes maps τ)
      (WeightedGlobalGoodOutputCatalog.mapCodes maps τ) := by sorry
