-- Prove2me | Theorems.hex_0b.hex_e0.Thm_ThreeSum_WeightedGlobalArenaPrefixInputs_ready
-- name    : ThreeSum.WeightedGlobalArenaPrefixInputs.ready
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-03T23:59:48.136588+00:00
-- url     : https://prove2.me/theorems/0be02467-7036-4adb-a245-448ca2677ef7
-- title:
--   Weighted Global Arena Prefix Inputs: ready
-- statement:
--   Full concrete controller readiness from the real retained prefix memory,
--   the physically emitted host header and the enumerated bank. No kernel
--   execution, source model, per-candidate guard or score oracle is assumed.
--
--   Source: https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/Weighted/Global/TernaryArenaPrefixInputs.lean#L69-L133
-- source:
--   https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/Weighted/Global/TernaryArenaPrefixInputs.lean#L69-L133

import Definitions.hex_36.hex_49.Def_Submission_Weighted_GlobalBank
import Definitions.hex_34.hex_40.Def_Submission_Weighted_Global_TernaryArenaOriginalInputs
import Definitions.hex_ab.hex_82.Def_Submission_Weighted_Global_TernaryArenaPrefixState
import Definitions.hex_e2.hex_f3.Def_Submission_Weighted_Global_TernaryArenaPreparedMemory
import Definitions.hex_d2.hex_f8.Def_Submission_Weighted_Global_TernaryArenaSeedDataReads
import Definitions.hex_56.hex_66.Def_Submission_Weighted_Global_TernaryArenaTensorGuardAllocation
import Definitions.hex_72.hex_f2.Def_Submission_Weighted_Global_TernaryArenaCandidateGuardAllocation
import Definitions.hex_53.hex_3f.Def_Submission_Weighted_Global_TernaryArenaCandidateScoreBounds
import Definitions.hex_0f.hex_ba.Def_Submission_Weighted_Global_TernaryArenaPrefixInputs
import Theorems.hex_08.hex_0f.Thm_ThreeSum_LightTernaryCountFrontend_row
import Theorems.hex_b6.hex_7d.Thm_ThreeSum_LightTernaryCountFrontend_rows
import Theorems.hex_35.hex_01.Thm_ThreeSum_LightTernaryQueryPlan_ready
import Theorems.hex_32.hex_39.Thm_ThreeSum_LightWeightedCountFrontend_row
import Theorems.hex_3a.hex_dc.Thm_ThreeSum_LightWeightedCountFrontend_rows
import Theorems.hex_06.hex_6e.Thm_ThreeSum_LightWeightedQueryPlan_ready
import Theorems.hex_1b.hex_8b.Thm_ThreeSum_WeightedGlobalArenaCountReady_ready
import Theorems.hex_36.hex_43.Thm_ThreeSum_WeightedGlobalArenaFrontBounds_capacity
import Theorems.hex_12.hex_bb.Thm_ThreeSum_WeightedGlobalArenaPrefixPrepare_ready
import Theorems.hex_47.hex_42.Thm_ThreeSum_WeightedGlobalArenaScoreScan_initial
import Theorems.hex_03.hex_b6.Thm_ThreeSum_WeightedGlobalArenaSeedScoreReady_ready
import Theorems.hex_a0.hex_cf.Thm_ThreeSum_WeightedGlobalArenaTensorReady_ready
attribute [local simp] ThreeSum.LightTernaryCountFrontend.row
attribute [local simp] ThreeSum.LightTernaryCountFrontend.rows
attribute [local simp] ThreeSum.LightWeightedCountFrontend.row
attribute [local simp] ThreeSum.LightWeightedCountFrontend.rows


set_option autoImplicit false
noncomputable section
open ThreeSum ThreeSum.WeightedGlobalArenaPrefixInputs
open Light TernaryJointType WeightedGlobalLocalParameters WeightedGlobalCoverGoodMaps WeightedGlobalArenaLayout
open WeightedGlobalArenaSourceSetup WeightedGlobalArenaSeedCandidate WeightedGlobalArenaSeedData
open WeightedGlobalArenaSelectedBudgets WeightedGlobalArenaAllocation
open TernaryOriginalRowMenu WeightedGlobalNativeCompleteFrontend
open TernaryExtensionEncoding
open LightWeightedGlobalSeedScoreFactory
variable {p m F : ℕ} [Fact p.Prime]
variable {E : Type*} [Field E] [Fintype E] [DecidableEq E] [Algebra (ZMod p) E]
set_option maxHeartbeats 10000000
set_option maxRecDepth 24000

theorem ThreeSum.WeightedGlobalArenaPrefixInputs.ready {lim : Limits} {depth K H M b drift scale n U seedCount featureBound tagBound positionCap j : ℕ}
    (maps : Fin F→Weight m p) (τ cap : ℕ) (Q : WeightedGlobalGoodOutputCatalog.Output m)
    (Alloc : Allocation maps τ cap M b K H drift scale)
    (I : Input) (A : Inputs) (ℓ : E→ₗ[ZMod p] ZMod p) (seeds : ℕ→E×E)
    (L R O : ℕ→ℕ→ℤ) (s : State (p := p) A) (catalog : ℕ→ℕ→ℕ) (initial μ : ℕ→ℤ)
    (hok : (WeightedGlobalArenaAllocationResources.need Alloc n U).Ok lim I.free depth)
    (hcap : I.capacity=capacity Alloc.D Alloc.E (n+U))
    (hr : j+1≤Nat.clog M (n^2)) (hJ : A.J=LightWeightedGlobalDimensions.J M b n U)
    (hnB : I.nB≤n) (hnC : I.nC≤n)
    (hO : I.requesterCount≤n*2^(LightWeightedGlobalDimensions.J M b n U))
    (hpos : positionCap≤n)
    (hseeds : seedCount≤(p^(LightWeightedGlobalDimensions.dim M b p K n U))^2)
    (hweight : I.weightCap≤WeightedGlobalArenaPrefixFootprints.weight H (4^fixedLength m) U)
    (htag : tagBound≤2*(4^fixedLength m)+1) (hweightLower : tagBound^2≤I.weightCap)
    (hprefix : I.prefixFree=addr I.free I.capacity 13)
    (hfamily : 1<F) (hN : 0<N m (j+1))
    (hlocal : ∀right,0<(localRecords maps cap right).length)
    (htime : WeightedGlobalArenaCountReady.queryTime (m := m) (r := j+1) I (valueCap (r := j+1) maps cap I)≤I.queryTime)
    (hcodes : Seg μ I.prefixFree ((bankCodes m (j+1)).map (fun c => (c : ℤ))))
    (hpowers : LightSubsetAddress.Powers μ (I.prefixFree+4^(N m (j+1))) (2*N m (j+1)))
    (ret : ℤ) (hheader : Seg μ (addr I.free I.capacity 1)
      (WeightedGlobalArenaHeaderAgreement.emittedHeader I p m F j Q ret))
    (h : Originals I A seedCount featureBound tagBound positionCap ℓ seeds L R O initial)
    (HM : WeightedGlobalArenaPrefixState.Memory I A (fun i t => L i t.val) (fun i t => R i t.val)
      (fun i t => O i t.val) j s catalog initial μ)
    (hτ : 0<τ) (hnonempty : 1≤(WeightedGlobalGoodOutputCatalog.raws maps τ).length) :
    WeightedGlobalArenaControllerCore.InputsReady (lim := lim) (depth := depth) (K := K)
      (U := tagBound) (n := seedCount) (positionCap := positionCap) maps τ cap Q I A
      (fun ordinal => data I A j featureBound ordinal ℓ (seeds ordinal) s.row
        (fun i t => L i t.val) (fun i t => R i t.val) (fun i t => O i t.val) s.rows catalog) μ L R := by sorry
