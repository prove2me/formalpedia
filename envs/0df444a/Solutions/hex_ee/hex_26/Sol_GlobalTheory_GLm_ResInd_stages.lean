-- Prove2me | solution 1 for GlobalTheory.GLm.ResInd.stages
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T11:04:22.230567+00:00
-- url     : https://prove2.me/submissions/d94e6dfb-afdc-4109-a243-78fd1d60217b

import Mathlib
import Definitions.hex_74.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsMirClass
import Definitions.hex_b4.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BlockParabolicUnitriangularSubgroupsGLnPrimeFielStatement
import Definitions.hex_74.hex_94.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MirabolicInductionBlockDiagEqHarishChandraGelfan
import Theorems.hex_84.hex_06.Thm_GlobalTheory_GLm_ResInd_sum_conj_fR
import Theorems.hex_09.hex_89.Thm_GlobalTheory_GLm_ResInd_card_inR
import Theorems.hex_7b.hex_60.Thm_GlobalTheory_GLm_ResInd_isUniUp_one
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_20.hex_23.Thm_GlobalTheory_GLm_ParBasic_isUniUp_one
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GLm GlobalTheory.GLm.ResInd
open Polynomial Formalism.MainNotions.ArithmeticCylinders GlobalTheory.GLq GlobalTheory.GLm
open scoped Classical
variable {g : ℕ} [Fact g.Prime]
namespace GlobalTheory.GLm.ResInd
theorem _root_.solution (ψ : AddChar (ZMod g) ℂ) (i n : ℕ) (hi : i ≤ n) (ρ : Gn g i → ℂ) (hρ : IsClass ρ)
    (h : Gn g n) :
    ((Finset.univ.filter fun p : Gn g n => InR i (p : Mt g n)).card : ℂ)⁻¹ *
      ∑ y : Gn g n, fR ψ i ρ (y⁻¹ * h * y) = hc i (n - i) ρ (gg ψ (n - i)) n h := by
  have hP0 : ((Finset.univ.filter fun p : Gn g n => InPar i (p : Mt g n)).card : ℂ) ≠ 0 := by
    rw [Nat.cast_ne_zero]
    refine Finset.card_ne_zero_of_mem (a := 1) (Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩)
    rw [Units.val_one]
    intro a b hb ha
    exact Matrix.one_apply_ne (Fin.ne_of_val_ne (by omega))
  have hU0 : ((Finset.univ.filter fun u : Gn g (n - i) => IsUniUp (u : Mt g (n - i))).card : ℂ) ≠ 0 := by
    rw [Nat.cast_ne_zero]
    refine Finset.card_ne_zero_of_mem (a := 1) (Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩)
    rw [Units.val_one]
    exact isUniUp_one _
  have hg : (g : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : g.Prime).ne_zero
  have hGi : (Fintype.card (Gn g i) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hgg : ∀ x : Gn g (n - i), ∑ w : Gn g (n - i), fU ψ (w⁻¹ * x * w) =
      ((Finset.univ.filter fun u : Gn g (n - i) => IsUniUp (u : Mt g (n - i))).card : ℂ) *
        gg ψ (n - i) x := by
    intro x
    unfold gg fU
    rw [mul_inv_cancel_left₀ hU0]
  have e2 : ∀ p : Gn g n, ∑ y : Gn g n, fR ψ i ρ (y⁻¹ * h * y) =
      ∑ y : Gn g n, fR ψ i ρ (p⁻¹ * (y⁻¹ * h * y) * p) := by
    intro p
    exact (Fintype.sum_equiv (Equiv.mulRight p) (fun y => fR ψ i ρ (p⁻¹ * (y⁻¹ * h * y) * p))
      (fun y => fR ψ i ρ (y⁻¹ * h * y))
      (fun y => by simp only [Equiv.coe_mulRight, mul_inv_rev, mul_assoc])).symm
  have hmain : ((Finset.univ.filter fun p : Gn g n => InPar i (p : Mt g n)).card : ℂ) *
      ∑ y : Gn g n, fR ψ i ρ (y⁻¹ * h * y) =
      (g : ℂ) ^ (i * (n - i)) * Fintype.card (Gn g i) *
        ((Finset.univ.filter fun u : Gn g (n - i) => IsUniUp (u : Mt g (n - i))).card : ℂ) *
        ∑ y : Gn g n, if InPar i ((y⁻¹ * h * y : Gn g n) : Mt g n) then
          ρ (toG (tl i ((y⁻¹ * h * y : Gn g n) : Mt g n))) *
            gg ψ (n - i) (toG (br i (n - i) ((y⁻¹ * h * y : Gn g n) : Mt g n))) else 0 := by
    have e1 : ((Finset.univ.filter fun p : Gn g n => InPar i (p : Mt g n)).card : ℂ) *
        ∑ y : Gn g n, fR ψ i ρ (y⁻¹ * h * y) =
        ∑ p : Gn g n, if InPar i (p : Mt g n) then ∑ y : Gn g n, fR ψ i ρ (y⁻¹ * h * y) else 0 := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have e3 : ∀ p : Gn g n, (if InPar i (p : Mt g n) then ∑ y : Gn g n, fR ψ i ρ (y⁻¹ * h * y) else 0) =
        ∑ y : Gn g n, (if InPar i (p : Mt g n) then fR ψ i ρ (p⁻¹ * (y⁻¹ * h * y) * p) else 0) := by
      intro p
      by_cases hp : InPar i (p : Mt g n)
      · simp only [if_pos hp]
        exact e2 p
      · simp only [if_neg hp, Finset.sum_const_zero]
    rw [e1, Finset.sum_congr rfl (fun p _ => e3 p), Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [sum_conj_fR ψ i n hi ρ hρ (y⁻¹ * h * y)]
    by_cases hz : InPar i ((y⁻¹ * h * y : Gn g n) : Mt g n)
    · rw [if_pos hz, if_pos hz, hgg]
      ring
    · rw [if_neg hz, if_neg hz]
      ring
  have hK := card_inR (g := g) i n hi
  have hKne : (g : ℂ) ^ (i * (n - i)) * Fintype.card (Gn g i) *
      ((Finset.univ.filter fun u : Gn g (n - i) => IsUniUp (u : Mt g (n - i))).card : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero _ hg) hGi) hU0
  have hS : ∑ y : Gn g n, fR ψ i ρ (y⁻¹ * h * y) =
      ((Finset.univ.filter fun p : Gn g n => InPar i (p : Mt g n)).card : ℂ)⁻¹ *
        ((g : ℂ) ^ (i * (n - i)) * Fintype.card (Gn g i) *
        ((Finset.univ.filter fun u : Gn g (n - i) => IsUniUp (u : Mt g (n - i))).card : ℂ) *
        ∑ y : Gn g n, if InPar i ((y⁻¹ * h * y : Gn g n) : Mt g n) then
          ρ (toG (tl i ((y⁻¹ * h * y : Gn g n) : Mt g n))) *
            gg ψ (n - i) (toG (br i (n - i) ((y⁻¹ * h * y : Gn g n) : Mt g n))) else 0) := by
    rw [← hmain, inv_mul_cancel_left₀ hP0]
  have hal : ∀ K Q T : ℂ, K ≠ 0 → K⁻¹ * (Q⁻¹ * (K * T)) = Q⁻¹ * T := by
    intro K Q T hK0
    rw [mul_left_comm, inv_mul_cancel_left₀ hK0]
  rw [hS, hK, hal _ _ _ hKne]
  rfl
end GlobalTheory.GLm.ResInd
