-- Prove2me | solution 1 for WeightedCache3SUMRefinement_e1ae71d.ThreeSum.WeightedGlobalArenaLoop.Ready.start
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-04T21:14:09.752578+00:00
-- url     : https://prove2.me/submissions/40b34a09-0455-4f7c-af2c-1d2ec58be283

import Definitions.hex_30.hex_b8.Def_WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_GlobalBank
import Definitions.hex_4f.hex_c5.Def_WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_Global_TernaryArenaLoopState
import Definitions.hex_a5.hex_db.Def_WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_Global_TernaryArenaLoop
import Theorems.hex_c7.hex_84.Thm_ThreeSum_LightBalancedOffset_offset_lt
import Theorems.hex_18.hex_9a.Thm_ThreeSum_TernarySignedLayout_offset_lt
import Theorems.hex_43.hex_97.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_WeightedGlobalArenaFrontBounds_capacity
import Theorems.hex_e1.hex_62.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_WeightedGlobalArenaHeaderAgreement_templateValues_length
import Theorems.hex_3a.hex_94.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_WeightedGlobalArenaLayout_offset_lt
import Theorems.hex_5a.hex_d4.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_WeightedGlobalArenaPhaseFrames_template
import Theorems.hex_65.hex_61.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_WeightedGlobalArenaPrefixState_Memory_rebase
import Theorems.hex_91.hex_cf.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_WeightedGlobalArenaPrefixState_start_initialized
import Theorems.hex_35.hex_4e.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_WeightedGlobalArenaScoreScan_initial


set_option autoImplicit false
open WeightedCache3SUMRefinement_e1ae71d
open _root_.ThreeSum
noncomputable section
open WeightedCache3SUMRefinement_e1ae71d.ThreeSum WeightedCache3SUMRefinement_e1ae71d.ThreeSum.WeightedGlobalArenaLoop
open Light TernaryJointType WeightedGlobalLocalParameters WeightedGlobalCoverGoodMaps WeightedGlobalArenaLayout
open WeightedGlobalArenaSourceSetup WeightedGlobalArenaSeedCandidate WeightedGlobalArenaSeedData
open WeightedGlobalArenaSelectedBudgets WeightedGlobalArenaAllocation WeightedGlobalArenaPrefixInputs
open LightWeightedGlobalSeedScoreFactory LightWeightedGlobalControllerFactory
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
variable {p m F K N : ℕ} [Fact p.Prime]
variable {E : Type*} [Field E] [Fintype E] [DecidableEq E] [Algebra (ZMod p) E]
namespace WeightedCache3SUMRefinement_e1ae71d.ThreeSum.WeightedGlobalArenaLoop
namespace Ready
theorem _root_.solution {S : Setup p m F K N E} {lim : Limits} {depth : ℕ}
    (H : Ready S lim depth) {μ ν : ℕ→ℤ}
    (hinit : LightWeightedGlobalPrefixInit.Initialized (config p 0 S.input S.arrays 0)
      (addr S.input.free S.input.capacity 3) (S.seedHeader 0) μ ν)
    (hkeep : Kept S.initial μ S.input.free)
    (hTemplate : Seg μ (addr S.input.free S.input.capacity 0)
      (WeightedGlobalArenaHeaderAgreement.templateValues S.input p m F)) : Invariant S 0 ν :=by
  have hc:=H.capacities 0 H.roundsPositive
  have HM:=WeightedGlobalArenaPrefixState.start_initialized (p:=p) S.input S.arrays (fun i t=>S.L i t.val)
    (fun i t=>S.R i t.val) (fun i t=>S.O i t.val) (S.seedHeader 0) μ ν hinit
  have template : Seg ν (addr S.input.free S.input.capacity 0)
      (WeightedGlobalArenaHeaderAgreement.templateValues S.input p m F):=by
    intro i hi
    have hx : addr S.input.free S.input.capacity 0+i<addr S.input.free S.input.capacity 1:=by
      apply offset_lt hi
      rw [WeightedGlobalArenaHeaderAgreement.templateValues_length]
      exact hc.1
    rw [hinit.2.2.2.2.2 _ (Or.inl (by unfold addr at *;omega))
      (Or.inl (by change addr S.input.free S.input.capacity 0+i<addr S.input.free S.input.capacity 4;unfold addr at *;omega))
      (Or.inl (by change addr S.input.free S.input.capacity 0+i<addr S.input.free S.input.capacity 7;unfold addr at *;omega))]
    exact hTemplate i hi
  exact ⟨(fun _ _=>0),HM.rebase hkeep,hinit.1,template,trivial⟩
end Ready
end WeightedCache3SUMRefinement_e1ae71d.ThreeSum.WeightedGlobalArenaLoop
