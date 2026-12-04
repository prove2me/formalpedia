-- Prove2me | solution 1 for Formalism.L2.Col.character_first_level_group
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T01:25:14.710385+00:00
-- url     : https://prove2.me/submissions/479fd65e-6708-4049-81f6-8f1780464ba8

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_f8.hex_ab.Def_Formalism_LocalToGlobal_Columns_NonDeg
import Definitions.hex_f1.hex_20.Def_Formalism_LocalToGlobal_Columns_CyclotomicIsCyclotomicExtension
import Definitions.hex_18.hex_a3.Def_Formalism_LocalToGlobal_Columns_AtTOwedC
import Definitions.hex_18.hex_90.Def_Formalism_LocalToGlobal_Columns_ChainInst
import Theorems.hex_1a.hex_84.Thm_Formalism_L2_Col_ciQ_notMem_sq
import Theorems.hex_10.hex_08.Thm_Formalism_L2_Col_ciQ_mem
import Theorems.hex_d9.hex_6a.Thm_Formalism_L2_Col_ciQ_ne_zero
import Theorems.hex_61.hex_43.Thm_Formalism_L2_Col_ciIntAt_zero
import Theorems.hex_a8.hex_b8.Thm_Formalism_L2_Col_redP_zero
import Theorems.hex_4d.hex_0b.Thm_Formalism_L2_Col_redP_sum
import Theorems.hex_08.hex_a0.Thm_Formalism_L2_Col_ciEntry
import Theorems.hex_c2.hex_d1.Thm_Formalism_L2_Col_ciJG_of_Cbe
import Theorems.hex_65.hex_e9.Thm_Formalism_L2_Col_ciInt_of_prX
import Theorems.hex_9c.hex_59.Thm_Formalism_L2_Col_ciEntB_X
import Theorems.hex_9a.hex_78.Thm_Formalism_L2_Col_entry_block_vanishing
import Theorems.hex_01.hex_c7.Thm_Formalism_L2_Col_ciJat
import Theorems.hex_09.hex_64.Thm_Formalism_L2_Col_ciSupSum
import Theorems.hex_11.hex_37.Thm_Formalism_L2_Col_ciPsi_zero
import Theorems.hex_9a.hex_91.Thm_Formalism_L2_Col_ciPsi0P
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_32.hex_25.Thm_Formalism_L2_Col_detChar_apply
import Theorems.hex_77.hex_d0.Thm_Formalism_L2_Col_supChar_val
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_8a.hex_4b.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_N_formula_822b8a863e08
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {X : Fields} {Pr : Primes X} (Ch : Chars X Pr Examples₂.R0.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) (S : Set ℕ)
  {mq : ℕ → rowSG Pr sel (mu0 X.F X.E X.K S) → X.K}
namespace Formalism.L2.Col
theorem _root_.solution (hX : X.Ok) (hPr : Pr.Ok) (w : Pr.vGs) (hw : w.1 ∈ rowSG Pr sel (mu0 X.F X.E X.K S))
    (hbar : ↥(colLev Ch 0 w).H) (g : Sp X.E (Examples₂.R0.N 0) ≃ₗ[X.E] Sp X.E (Examples₂.R0.N 0))
    (r : AutY X Examples₂.R0 0) (hr : r ∈ Loc.Cbe (Jat (Pr := Pr) (R := Examples₂.R0) false 0 w.1) 1)
    (hrg : ∀ x, r (Loc.inX X.E (Examples₂.R0.N 0) (cOf Examples₂.R0 0) x) = Loc.inX X.E (Examples₂.R0.N 0) (cOf Examples₂.R0 0) (g x))
    (hred : ∀ x ∈ stdAt X.E (Examples₂.R0.N 0) w.1, redV w.1 (g x) = hbar.1.1.mulVec (redV w.1 x)) :
    ((((colLev Ch 0 w).lam hbar : X.Kˣ) : X.K)) =
      chiInv Ch sel (mu0 X.F X.E X.K S) (ciCst Ch (rowSG Pr sel (mu0 X.F X.E X.K S)) mq) 0 ⟨w.1, hw⟩ 1 r := by
  have hq := ciQ_mem (E := X.E) w.1
  have hu := ciQ_notMem_sq hX hPr w.2
  have hq0 := ciQ_ne_zero hu
  rw [ciJat 0 w.2] at hr
  have hJ := ciJG_of_Cbe hr
  have hgi := ciInt_of_prX ⟨r, hr, hrg⟩
  have hfr0 : cOf Examples₂.R0 0 = 0 ∨ Examples₂.R0.k = Examples₂.R0.N 0 := Or.inr rfl
  unfold chiInv
  have hn1 : Loc.n1Arg r = 0 := by
    unfold Loc.n1Arg
    rw [show cOf Examples₂.R0 0 - 1 = 0 from rfl, Finset.range_zero, Finset.sum_empty]
  rw [hn1]
  show _ = (ciPsi Ch _ 0)⁻¹ * _
  rw [ciPsi_zero, inv_one, one_mul, inv_one, one_mul, mul_one]
  unfold lamRow
  rw [if_pos w.2]
  unfold LocE.lamGB LocE.lamGv
  rw [ciPsi0P, Finset.range_zero, Finset.prod_empty, mul_one]
  have e1 : (((colLev Ch 0 w).lam hbar : X.Kˣ) : X.K) =
      ((lamX (Ch.psi0 w) (extChi fun s => Ch.chi s w) (Examples₂.R0.N 0) Examples₂.R0.k Examples₂.R0.m Examples₂.R0.t 0 ⟨hbar.1, hbar.2⟩ : X.Kˣ) : X.K) := rfl
  rw [e1]
  unfold lamX lamGen
  rw [MonoidHom.mul_apply, Units.val_mul, supChar_val, MonoidHom.comp_apply, detChar_apply]
  simp only [List.replicate, List.length_nil, Finset.range_zero, Finset.prod_empty, Units.val_one, mul_one]
  congr 1
  rw [ciSupSum]
  have hint : ∀ i ∈ Finset.range (Examples₂.R0.r - 1), IntAt w.1 (LocE.entB (qOf w.1) Examples₂.R0.k (cOf Examples₂.R0 0) (Examples₂.R0.N 0)
      (cOf Examples₂.R0 0) (Examples₂.R0.N 0) (fun i => i + 1) (fun i => i + 1) r.toLinearMap i (i + 1)) := by
    intro i hi
    simp only [Finset.mem_range, show Examples₂.R0.r - 1 = 8 from rfl] at hi
    by_cases h7 : i < 7
    · rw [ciEntB_X hfr0 _ _ hrg (show i < Examples₂.R0.N 0 by simp [Examples₂.exampleRanks_N_formula]; omega) (show i + 1 < Examples₂.R0.N 0 by simp [Examples₂.exampleRanks_N_formula]; omega)]
      exact hgi _ _
    · rw [show i = Examples₂.R0.N 0 - 1 by simp [Examples₂.exampleRanks_N_formula]; omega, show Examples₂.R0.N 0 - 1 + 1 = Examples₂.R0.N 0 from rfl,
        entry_block_vanishing hfr0 _ _ hr.1 (by simp [Examples₂.exampleRanks_N_formula]) (by decide)]
      exact ciIntAt_zero
  rw [redP_sum _ _ hint, show Examples₂.R0.r - 1 = Examples₂.R0.N 0 from rfl]
  refine Finset.sum_congr rfl fun i hi => ?_
  simp only [Finset.mem_range, Examples₂.exampleRanks_N_formula] at hi
  by_cases h7 : i < 7
  · rw [dif_pos ⟨by simp [Examples₂.exampleRanks_N_formula]; omega, by simp; omega, by simp [SX]; omega⟩,
      ciEntB_X hfr0 _ _ hrg (show i < Examples₂.R0.N 0 by simp [Examples₂.exampleRanks_N_formula]; omega) (show i + 1 < Examples₂.R0.N 0 by simp [Examples₂.exampleRanks_N_formula]; omega)]
    exact ciEntry hred _ _
  · rw [dif_neg (by simp [Examples₂.exampleRanks_N_formula]; omega), show i = Examples₂.R0.N 0 - 1 by simp [Examples₂.exampleRanks_N_formula]; omega,
      show Examples₂.R0.N 0 - 1 + 1 = Examples₂.R0.N 0 from rfl, entry_block_vanishing hfr0 _ _ hr.1 (by simp [Examples₂.exampleRanks_N_formula]) (by decide), redP_zero]
end Formalism.L2.Col
