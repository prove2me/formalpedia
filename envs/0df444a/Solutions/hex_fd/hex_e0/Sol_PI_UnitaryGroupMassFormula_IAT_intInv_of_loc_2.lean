-- Prove2me | solution 2 for PI.UnitaryGroupMassFormula.IAT.intInv_of_loc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T08:15:21.112159+00:00
-- url     : https://prove2.me/submissions/965ce72c-a7eb-4876-a002-2e993b266016

import Definitions.hex_e8.hex_e1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IntegralityAtPrimeLattices_NatNotMemPv
import Definitions.hex_c6.hex_73.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IntegralityAtPrimeLattices_RootOfUnityInt
import Definitions.hex_7c.hex_c8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IntegralityAtPrimeLattices_IntInvOfLoc
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_9a.hex_82.Thm_Formalism_Q3_CMRootsOfUnity_not_dvd_one
import Theorems.hex_e8.hex_47.Thm_Formalism_SL_P_SphereChartDerivatives_sn_cast
import Theorems.hex_90.hex_4e.Thm_Formalism_SL_P_SphereChartDerivatives_sn_last
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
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
import Theorems.hex_e3.hex_32.Thm_PI_UnitaryGroupMassFormula_IAT_coord_mem
import Theorems.hex_1e.hex_df.Thm_PI_UnitaryGroupMassFormula_IAT_nat_not_mem_Pv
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
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.blk_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_val
attribute [local simp] Formalism.FourierDecayAlt.P.A5x5.mv_apply
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Formalism.SL.P.SphereChartDerivatives.sn_cast
attribute [local simp] Formalism.SL.P.SphereChartDerivatives.sn_last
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
noncomputable section
open NumberField Ideal Matrix
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.IAT
open Formalism.BasicNotions Formalism.L2.Forms Formalism.L2.Host Formalism.L2.GlobalTheoryTheory.LocalLatticeBases Formalism.UG
variable {D : D7} {u : D.what₂.Word}
namespace PI.UnitaryGroupMassFormula.IAT
theorem _root_.solution (A : AtTTied u) (w : D.what₂.places.Pl) (hw : Formalism.MainNotions.product_first_zeroth_parts.OverT D u w)
    (hseen : (D.fm u).seenP w = true) (v : (D.mem u).A.vT) {n : ℕ} {X Y : Submodule (𝓞 D.host.E) (Fin n → D.host.E)}
    (Bx By g : GL (Fin n) D.host.E)
    (hBx : IsLocBasis (D.mem u).A.T (X : Set (Fin n → D.host.E)) Bx)
    (hBy : IsLocBasis (D.mem u).A.T (Y : Set (Fin n → D.host.E)) By)
    (h1 : Y ≤ Formalism.HermitianLatticesTheory.localization₂ (A.Pv v) (mulLat (g : Matrix (Fin n) (Fin n) D.host.E) X))
    (h2 : mulLat (g : Matrix (Fin n) (Fin n) D.host.E) X ≤ Formalism.HermitianLatticesTheory.localization₂ (A.Pv v) Y) :
    IntInv w (atInf (embT D) ((Bx⁻¹ : GL (Fin n) D.host.E) : Matrix (Fin n) (Fin n) D.host.E) ((D.fm u).tauOf w v) *
      atInf (embT D) ((g⁻¹ : GL (Fin n) D.host.E) : Matrix (Fin n) (Fin n) D.host.E) ((D.fm u).tauOf w v) *
      atInf (embT D) (By : Matrix (Fin n) (Fin n) D.host.E) ((D.fm u).tauOf w v)) := by
  have hT1 : ¬ (D.mem u).A.T ∣ 1 := (D.mem u).A.T_prime.not_dvd_one
  have hcol : ∀ (L : Submodule (𝓞 D.host.E) (Fin n → D.host.E)) (B : GL (Fin n) D.host.E),
      IsLocBasis (D.mem u).A.T (L : Set (Fin n → D.host.E)) B → ∀ b : Fin n, ∃ s : ℕ,
        ¬ (D.mem u).A.T ∣ s ∧
          (s : D.host.E) • ((B : Matrix (Fin n) (Fin n) D.host.E) *ᵥ Pi.single b 1) ∈ L := by
    intro L B hB b
    refine (hB _).mpr ⟨1, hT1, fun a => ?_⟩
    rw [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec, Nat.cast_one, one_mul]
    by_cases h : a = b
    · subst h
      rw [Pi.single_eq_same]
      exact ⟨1, map_one _⟩
    · rw [Pi.single_eq_of_ne h]
      exact ⟨0, map_zero _⟩
  have hprime : ∀ (t : 𝓞 D.host.E) (s : ℕ), t ∉ A.Pv v → ¬ (D.mem u).A.T ∣ s →
      t * (s : 𝓞 D.host.E) ∉ A.Pv v := by
    intro t s ht hs hmem
    rcases (inferInstance : (A.Pv v).IsPrime).mem_or_mem hmem with h | h
    · exact ht h
    · exact nat_not_mem_Pv A v s hs h
  have hsmul : ∀ (t : 𝓞 D.host.E) (s : ℕ) (z : Fin n → D.host.E),
      (t * (s : 𝓞 D.host.E)) • z = t • ((s : D.host.E) • z) := by
    intro t s z
    rw [mul_smul, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul]
  have hN : ∀ a b, embT D ((D.fm u).tauOf w v)
      ((((Bx⁻¹ : GL (Fin n) D.host.E) : Matrix (Fin n) (Fin n) D.host.E) *
        ((g⁻¹ : GL (Fin n) D.host.E) : Matrix (Fin n) (Fin n) D.host.E) *
        (By : Matrix (Fin n) (Fin n) D.host.E)) a b) ∈ bwA_Ow D w := by
    intro a b
    obtain ⟨s, hs, hsY⟩ := hcol Y By hBy b
    obtain ⟨t, ht, htm⟩ : ∃ t ∈ (A.Pv v).primeCompl, t • ((s : D.host.E) •
        ((By : Matrix (Fin n) (Fin n) D.host.E) *ᵥ Pi.single b 1)) ∈
        mulLat (g : Matrix (Fin n) (Fin n) D.host.E) X := h1 hsY
    obtain ⟨x', hx', hgx⟩ := Submodule.mem_map.mp htm
    have hgx' : (g : Matrix (Fin n) (Fin n) D.host.E) *ᵥ x' = t • ((s : D.host.E) •
        ((By : Matrix (Fin n) (Fin n) D.host.E) *ᵥ Pi.single b 1)) := hgx
    have hx'eq : x' = (t * (s : 𝓞 D.host.E)) •
        (((g⁻¹ : GL (Fin n) D.host.E) : Matrix (Fin n) (Fin n) D.host.E) *ᵥ
          ((By : Matrix (Fin n) (Fin n) D.host.E) *ᵥ Pi.single b 1)) := by
      calc x' = ((g⁻¹ : GL (Fin n) D.host.E) : Matrix (Fin n) (Fin n) D.host.E) *ᵥ
            ((g : Matrix (Fin n) (Fin n) D.host.E) *ᵥ x') := by
              rw [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]
        _ = _ := by rw [hgx', Matrix.mulVec_smul, Matrix.mulVec_smul, hsmul]
    have hmemX := hx'eq ▸ hx'
    have hc := coord_mem A w hw hseen v hBx _ _ (hprime t s ht hs) hmemX a
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_single_one] at hc
    exact hc
  have hN' : ∀ a b, embT D ((D.fm u).tauOf w v)
      ((((By⁻¹ : GL (Fin n) D.host.E) : Matrix (Fin n) (Fin n) D.host.E) *
        (g : Matrix (Fin n) (Fin n) D.host.E) *
        (Bx : Matrix (Fin n) (Fin n) D.host.E)) a b) ∈ bwA_Ow D w := by
    intro a b
    obtain ⟨s, hs, hsX⟩ := hcol X Bx hBx b
    have hm : (g : Matrix (Fin n) (Fin n) D.host.E) *ᵥ ((s : D.host.E) •
        ((Bx : Matrix (Fin n) (Fin n) D.host.E) *ᵥ Pi.single b 1)) ∈
        mulLat (g : Matrix (Fin n) (Fin n) D.host.E) X := Submodule.mem_map_of_mem hsX
    obtain ⟨t, ht, htY⟩ : ∃ t ∈ (A.Pv v).primeCompl, t • ((g : Matrix (Fin n) (Fin n) D.host.E) *ᵥ
        ((s : D.host.E) • ((Bx : Matrix (Fin n) (Fin n) D.host.E) *ᵥ Pi.single b 1))) ∈ Y := h2 hm
    have heq : (t * (s : 𝓞 D.host.E)) • ((g : Matrix (Fin n) (Fin n) D.host.E) *ᵥ
        ((Bx : Matrix (Fin n) (Fin n) D.host.E) *ᵥ Pi.single b 1)) =
        t • ((g : Matrix (Fin n) (Fin n) D.host.E) *ᵥ
        ((s : D.host.E) • ((Bx : Matrix (Fin n) (Fin n) D.host.E) *ᵥ Pi.single b 1))) := by
      rw [hsmul, Matrix.mulVec_smul]
    rw [← heq] at htY
    have hc := coord_mem A w hw hseen v hBy _ _ (hprime t s ht hs) htY a
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_single_one] at hc
    exact hc
  have hprod : ((Bx⁻¹ : GL (Fin n) D.host.E) : Matrix (Fin n) (Fin n) D.host.E) *
      ((g⁻¹ : GL (Fin n) D.host.E) : Matrix (Fin n) (Fin n) D.host.E) *
      (By : Matrix (Fin n) (Fin n) D.host.E) *
      (((By⁻¹ : GL (Fin n) D.host.E) : Matrix (Fin n) (Fin n) D.host.E) *
        (g : Matrix (Fin n) (Fin n) D.host.E) * (Bx : Matrix (Fin n) (Fin n) D.host.E)) = 1 := by
    simp [mul_assoc]
  refine ⟨(((By⁻¹ : GL (Fin n) D.host.E) : Matrix (Fin n) (Fin n) D.host.E) *
      (g : Matrix (Fin n) (Fin n) D.host.E) * (Bx : Matrix (Fin n) (Fin n) D.host.E)).map
        (embT D ((D.fm u).tauOf w v)), ?_, ?_, ?_⟩
  · show ((Bx⁻¹ : GL (Fin n) D.host.E) : Matrix (Fin n) (Fin n) D.host.E).map
        (embT D ((D.fm u).tauOf w v)) *
      ((g⁻¹ : GL (Fin n) D.host.E) : Matrix (Fin n) (Fin n) D.host.E).map
        (embT D ((D.fm u).tauOf w v)) *
      (By : Matrix (Fin n) (Fin n) D.host.E).map (embT D ((D.fm u).tauOf w v)) * _ = 1
    rw [← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_mul, hprod,
      Matrix.map_one _ (map_zero _) (map_one _)]
  · intro a b
    show (((Bx⁻¹ : GL (Fin n) D.host.E) : Matrix (Fin n) (Fin n) D.host.E).map
        (embT D ((D.fm u).tauOf w v)) *
      ((g⁻¹ : GL (Fin n) D.host.E) : Matrix (Fin n) (Fin n) D.host.E).map
        (embT D ((D.fm u).tauOf w v)) *
      (By : Matrix (Fin n) (Fin n) D.host.E).map (embT D ((D.fm u).tauOf w v))) a b ∈ bwA_Ow D w
    rw [← Matrix.map_mul, ← Matrix.map_mul, Matrix.map_apply]
    exact hN a b
  · intro a b
    exact hN' a b
end PI.UnitaryGroupMassFormula.IAT
