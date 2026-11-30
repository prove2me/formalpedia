-- Prove2me | solution 1 for WeightedCache3SUMRefinement_e1ae71d.ThreeSum.WeightedGlobalArenaTerminalReceipt.source_input_signed
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-04T22:09:54.893084+00:00
-- url     : https://prove2.me/submissions/3db6959f-4cec-4804-b633-276e5306cc7a

import Definitions.hex_30.hex_b8.Def_WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_GlobalBank
import Definitions.hex_1d.hex_df.Def_WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_Global_TernaryArenaPhaseBudget
import Definitions.hex_3d.hex_bd.Def_WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_Global_TernaryArenaFinalMetadata
import Definitions.hex_64.hex_9c.Def_WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_Global_TernaryArenaFinalSolver
import Definitions.hex_4f.hex_c5.Def_WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_Global_TernaryArenaLoopState
import Definitions.hex_11.hex_ee.Def_WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_Global_TernaryArenaPreparedMemory
import Definitions.hex_2b.hex_18.Def_WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_Global_TernaryArenaTerminalReceipt
import Theorems.hex_ff.hex_d2.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_WeightedGlobalArenaTerminalReceipt_source_input_run
import Theorems.hex_e7.hex_be.Thm_ThreeSum_LightOriginalSurvivorPair_Resources_run
import Theorems.hex_4d.hex_c1.Thm_ThreeSum_LightTernaryMomentChannels_left_bound
import Theorems.hex_03.hex_bc.Thm_ThreeSum_LightTernaryMomentChannels_right_bound
import Theorems.hex_d6.hex_fb.Thm_ThreeSum_TernarySourceExecutionFactory_Ready_run
import Theorems.hex_23.hex_88.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_LightWeightedGlobalCertifiedMomentDriver_Resources_run
import Theorems.hex_dc.hex_ff.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_LightWeightedGlobalControllerFactory_Candidate_run
import Theorems.hex_a4.hex_89.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_LightWeightedGlobalControllerFactory_SpanGuard_run
import Theorems.hex_3b.hex_bd.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_LightWeightedGlobalControllerFactory_run
import Theorems.hex_b1.hex_58.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_LightWeightedGlobalPrefixPhases_LoopPlan_run
import Theorems.hex_65.hex_27.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_LightWeightedGlobalPrefixPhases_Phase_run
import Theorems.hex_91.hex_19.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_LightWeightedGlobalPrefixStep_PrepareReady_run
import Theorems.hex_29.hex_f8.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_LightWeightedGlobalSeedScoreFactory_Ready_run
import Theorems.hex_82.hex_4b.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_LightWeightedGlobalTensorFactory_Ready_run
import Theorems.hex_9c.hex_89.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_WeightedCountExecutionFactory_Ready_run
import Theorems.hex_18.hex_aa.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_WeightedGlobalArenaScoreScan_KeepInputs_trans
import Theorems.hex_32.hex_15.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_WeightedGlobalArenaSelectedSigned_input_eq
import Theorems.hex_67.hex_60.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_WeightedGlobalArenaSelectedSigned_left_bound
import Theorems.hex_e5.hex_d5.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_WeightedGlobalArenaSelectedSigned_requester_bound
import Theorems.hex_77.hex_a7.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_WeightedGlobalArenaSelectedSigned_right_bound
import Theorems.hex_c3.hex_76.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_WeightedGlobalArenaSelectedSigned_signed_nonnegative
import Theorems.hex_63.hex_6e.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_WeightedGlobalMomentWeightBounds_left_bound
import Theorems.hex_ed.hex_88.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_WeightedGlobalMomentWeightBounds_right_bound
import Theorems.hex_df.hex_5d.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_WeightedSourceCountExecutionFactory_Ready_run


set_option autoImplicit false
open WeightedCache3SUMRefinement_e1ae71d
open _root_.ThreeSum
noncomputable section
open WeightedCache3SUMRefinement_e1ae71d.ThreeSum WeightedCache3SUMRefinement_e1ae71d.ThreeSum.WeightedGlobalArenaTerminalReceipt
open Light WeightedGlobalArenaLayout WeightedGlobalArenaSourceSetup WeightedGlobalArenaSeedCandidate
open WeightedGlobalArenaSeedData WeightedGlobalArenaSelectedBudgets WeightedGlobalArenaBudgetExistence WeightedGlobalArenaFamilyBudget
open WeightedGlobalArenaSelectedSigned WeightedGlobalArenaSelectedTerminal WeightedGlobalCoverGoodMaps WeightedGlobalLocalParameters
open LightWeightedGlobalSeedScoreFactory LightWeightedGlobalControllerFactory
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 7000000
variable {p m F N : ℕ} [Fact p.Prime]
variable {E : Type*} [Field E] [Fintype E] [DecidableEq E] [Algebra (ZMod p) E]
namespace WeightedCache3SUMRefinement_e1ae71d.ThreeSum.WeightedGlobalArenaTerminalReceipt
theorem _root_.solution (maps : Fin F→Weight m p) (τ cap U V scoreBound tag : ℕ)
    (Q : WeightedGlobalGoodOutputCatalog.Output m) (I : Input) (A : Inputs) (j radix K n nA U0 : ℕ)
    (e : (E×E)≃Fin N) (ℓ : E→ₗ[ZMod p] ZMod p) (X B C : ℕ→ℤ)
    (catalogs : ℕ→ℕ→ℕ→ℕ) (catalog : ℕ→ℕ→ℕ)
    (hb : 1<radix) (hp : radix≤p) (hbase : WeightedGlobalArenaSelectedSigned.base I A.J nA=I) :
    let L := left U radix A.J B
    let R := right U radix A.J C
    let O := requester U radix A.J X
    let s := run maps τ cap U V scoreBound Q I A radix K n U0 e ℓ L R O catalogs j
    let f := WeightedGlobalArenaPhase.family maps τ cap tag Q I A j radix ℓ (seedAt e) L R O s catalog
    let i := f.pick K N (p^(j+1)) (p^(j+1)) ((p^(2*K))^(j+1))
      (9^(j+1)*n^2) (9^(j+1)*n^2) (U0*((9*pairFactor m F K)*(2^((fixedPi m 2)*K)))^(j+1))-1
    let s' := run maps τ cap U V scoreBound Q I A radix K n U0 e ℓ L R O catalogs (j+1)
    sourceInput I A i (f.candidate i).data=
      WeightedGlobalArenaNativeComplete.input I U radix nA (selectedHash A s' (j+1)) X B C := by
  intro L R O s f i s'
  have hh := source_input_run maps τ cap U V scoreBound tag Q I A j radix K n U0 e ℓ L R O catalogs catalog
    (fun i t => signed_nonnegative hp (left_bound hb B i t.val))
    (fun i t => signed_nonnegative hp (right_bound hb C i t.val))
    (fun i t => signed_nonnegative hp (requester_bound hb X i t.val))
  have hs := WeightedGlobalArenaSelectedSigned.input_eq I A s' (j+1) U radix nA X B C
  rw [hbase] at hs
  exact hh.trans hs
end WeightedCache3SUMRefinement_e1ae71d.ThreeSum.WeightedGlobalArenaTerminalReceipt
