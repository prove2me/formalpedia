-- Prove2me | solution 2 for GlobalTheory.ThKTorus.ScaleBound.prod_scale_pow
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T17:38:45.979798+00:00
-- url     : https://prove2.me/submissions/c04c93ee-2293-479b-8e59-ec588cc9f3c1

import Mathlib
import Definitions.hex_cf.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MajINonneg
import Definitions.hex_17.hex_9d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsSmoothModerateOfIsAutFunSm_10e9c0855567bdca
import Definitions.hex_ed.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUSplittingTrRep
import Definitions.hex_b2.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalIntertwinerUniqueScalarStatement
import Definitions.hex_4f.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilEigenExtendsContinuousStatement
import Definitions.hex_18.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilEigenContinuousInverseStatement
import Definitions.hex_65.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrictedTensorSchwartzStatement
import Definitions.hex_f3.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchrodingerIntertwinerL2ConstantStatement
import Definitions.hex_de.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralInfiniteScalingStatement
import Definitions.hex_e7.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenIntertwinerTransitive
import Definitions.hex_33.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicSchwartzMemL2
import Definitions.hex_c8.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairFrameBlocksEvaluation
import Theorems.hex_3a.hex_23.Thm_Formalism_DivisionValues_W5_blk
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix ENNReal
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThKSoDecay GlobalTheory.ThKTorus
noncomputable section
open GlobalTheory GlobalTheory.ThKTorus GlobalTheory.ThKTorus.ScaleBound
variable {F : Type} [Field F] [NumberField F]
theorem _root_.solution {κ : Type} [Fintype κ] [DecidableEq κ] {q : ℕ} (blk : Fin q → Finset κ) (t : Fin q → ℝ)
    (ht : ∀ i, 0 < t i) (f : ℕ) :
    ∏ j, (∏ i, if j ∈ blk i then t i else 1) ^ f = (∏ i, t i ^ (((f * (blk i).card : ℕ) : ℝ) / 2)) ^ 2 := by
  have hL : ∀ i, ∏ j, (if j ∈ blk i then t i else 1) ^ f = t i ^ (f * (blk i).card) := by
    intro i
    simp_rw [ite_pow, one_pow]
    rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const, ← pow_mul]
  have hR : ∀ i, (t i ^ (((f * (blk i).card : ℕ) : ℝ) / 2)) ^ 2 = t i ^ (f * (blk i).card) := by
    intro i
    rw [← Real.rpow_natCast (t i ^ _) 2, ← Real.rpow_mul (ht i).le, ← Real.rpow_natCast]
    congr 1; push_cast; ring
  calc ∏ j, (∏ i, if j ∈ blk i then t i else 1) ^ f
      = ∏ j, ∏ i, (if j ∈ blk i then t i else 1) ^ f := by simp_rw [Finset.prod_pow]
    _ = ∏ i, ∏ j, (if j ∈ blk i then t i else 1) ^ f := Finset.prod_comm
    _ = ∏ i, t i ^ (f * (blk i).card) := Finset.prod_congr rfl fun i _ => hL i
    _ = ∏ i, (t i ^ (((f * (blk i).card : ℕ) : ℝ) / 2)) ^ 2 := Finset.prod_congr rfl fun i _ => (hR i).symm
    _ = _ := Finset.prod_pow _ _ _
