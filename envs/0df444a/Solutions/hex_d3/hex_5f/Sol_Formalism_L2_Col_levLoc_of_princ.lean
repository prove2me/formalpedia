-- Prove2me | solution 1 for Formalism.L2.Col.levLoc_of_princ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T20:43:45.624415+00:00
-- url     : https://prove2.me/submissions/66b2b15d-fa2d-41de-a674-19114d0a632d

import Definitions.hex_18.hex_73.Def_Formalism_LocalToGlobal_Columns_RecLevelLoc
import Definitions.hex_68.hex_7f.Def_Formalism_LocalToGlobal_Columns_RecLevelLocT
import Theorems.hex_11.hex_1f.Thm_Formalism_L2_Col_rll_put_entry
import Theorems.hex_ca.hex_28.Thm_Formalism_L2_Col_rll_single_mem_std
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_49.hex_0e.Thm_Formalism_L2_Col_mem_mirabolicLevel_iff_reduction
import Theorems.hex_4e.hex_50.Thm_Formalism_L2_Col_rll_locL_base
import Theorems.hex_af.hex_41.Thm_Formalism_L2_Col_rll_locL_std
import Theorems.hex_9a.hex_47.Thm_Formalism_L2_Col_rll_put_mem_St
import Theorems.hex_dc.hex_f7.Thm_Formalism_L2_Col_rll_put_mem_UAd
import Theorems.hex_65.hex_dd.Thm_Formalism_L2_Col_rll_put_red
import Theorems.hex_a9.hex_f0.Thm_Formalism_L2_Col_rll_put_self
import Theorems.hex_35.hex_6c.Thm_Formalism_L2_DIV_frGL_pullFr
import Theorems.hex_79.hex_14.Thm_Formalism_L2_DIV_resS_eq_zero_iff
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_dd.hex_fe.Thm_Formalism_UG_P_afsplit_IE_int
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
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.L2.DIV (Pl kP St redAt redFn resS)
open Formalism.UG Formalism.UG.P
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
variable (hc : Formalism.BasicNotions.CMData F E) (n : ℕ) [NeZero n] (ST SG : Finset (Pl E)) (H : Subgroup (GLG E n SG))
namespace Formalism.L2.Col
theorem _root_.solution (v : HeightOneSpectrum (𝓞 F)) (g : ℕ) (hT : v ∉ plUnder F ST)
    (hg : ∀ w ∈ SG, IsOver v w → (g : 𝓞 E) ∈ w.asIdeal) (x : GL (Fin n) (E ⊗[F] v.adicCompletion F))
    (hx : x ∈ levelVL hc.sig (1 : Matrix (Fin n) (Fin n) E) v (baseLb E n ST))
    (hp : ∀ y ∈ Formalism.L2.Herm.locL v (baseLb E n ST), ∃ z ∈ Formalism.L2.Herm.locL v (baseLb E n ST),
      (x : Matrix (Fin n) (Fin n) (E ⊗[F] v.adicCompletion F)) *ᵥ y - y = (g : E ⊗[F] v.adicCompletion F) • z) :
    x ∈ levLoc hc n ST SG H v := by
  have hU : x ∈ UPts hc.sig (1 : Matrix (Fin n) (Fin n) E) (v.adicCompletion F) := (Subgroup.mem_inf.mp hx).1
  have hbase : Formalism.L2.Herm.locL v (baseLb E n ST) = Formalism.L2.Herm.locL v (stdLat E n) :=
    rll_locL_base (n := n) (ST := ST) v hT
  have hstab : x ∈ stabGL (Formalism.L2.Herm.locL v (stdLat E n)) := by
    rw [← hbase]
    exact (Subgroup.mem_inf.mp hx).2
  have hS : rll_put n v x ∈ St (1 : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) :=
    rll_put_mem_St (n := n) v hstab
  have hUA : rll_put n v x ∈ UAd hc n := rll_put_mem_UAd (hc := hc) (n := n) v hU
  have hJ : rll_put n v x ∈ J0 hc n ST := by
    rw [mem_mirabolicLevel_iff_reduction]
    refine ⟨hUA, hS, fun P hP => ?_⟩
    rw [rll_put_red (n := n) v x hS P (fun hv => hT ⟨P, hP, hv⟩)]
    exact one_mem _
  have hred : redG hc n ST SG ⟨rll_put n v x, hJ⟩ = 1 := by
    funext w
    show redAt (1 : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) w.1 ⟨rll_put n v x, hS⟩ = 1
    by_cases hw : IsOver v w.1
    · set k := Formalism.L2.DIV.pullFr (1 : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) ⟨rll_put n v x, hS⟩ with hkdef
      have hk : ∀ i j, (((k : Matrix (Fin n) (Fin n) (Formalism.L2.Herm.intAf F E)) i j : Formalism.L2.Herm.intAf F E) :
          E ⊗[F] Formalism.L2.Herm.Af F) = (rll_put n v x : Matrix (Fin n) (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) i j := by
        intro i j
        have e := congrArg (fun y : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F) =>
          (y.val : Matrix (Fin n) (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) i j)
          (Formalism.L2.DIV.frGL_pullFr (1 : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) ⟨rll_put n v x, hS⟩)
        simpa [Formalism.L2.DIV.frGL, Formalism.L2.DIV.intGL, bc, MulAut.conj_apply, ← hkdef] using e
      have h1ij : ∀ i j, (((1 : Matrix (Fin n) (Fin n) (Formalism.L2.Herm.intAf F E)) i j : Formalism.L2.Herm.intAf F E) :
          E ⊗[F] Formalism.L2.Herm.Af F) = (1 : Matrix (Fin n) (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) i j := by
        intro i j
        rcases eq_or_ne i j with rfl | hij
        · rw [Matrix.one_apply_eq, Matrix.one_apply_eq]; rfl
        · rw [Matrix.one_apply_ne hij, Matrix.one_apply_ne hij]; rfl
      have hgS : ((g : Formalism.L2.Herm.intAf F E)) ∈ Formalism.L2.DIV.idS F w.1.asIdeal := by
        have e : ((g : Formalism.L2.Herm.intAf F E)) = Formalism.L2.DIV.oToS F E (g : 𝓞 E) := by rw [map_natCast]
        rw [e]
        exact Ideal.mem_map_of_mem _ (hg w.1 w.2 hw)
      have hmem : ∀ i j, (k : Matrix (Fin n) (Fin n) (Formalism.L2.Herm.intAf F E)) i j -
          (1 : Matrix (Fin n) (Fin n) (Formalism.L2.Herm.intAf F E)) i j ∈ Formalism.L2.DIV.idS F w.1.asIdeal := by
        intro i j
        have hy : (Pi.single j 1 : Fin n → E ⊗[F] v.adicCompletion F) ∈ Formalism.L2.Herm.locL v (baseLb E n ST) := by
          rw [hbase]; exact rll_single_mem_std n v j
        obtain ⟨z, hz, hxz⟩ := hp _ hy
        rw [hbase, rll_locL_std, Formalism.UG.stdLat, Submodule.mem_pi] at hz
        obtain ⟨s, hs⟩ := hz i (Set.mem_univ i)
        have hzi : z i = (s : E ⊗[F] v.adicCompletion F) := hs.symm
        have hmv := congrFun hxz i
        have hxij : (x : Matrix (Fin n) (Fin n) (E ⊗[F] v.adicCompletion F)) i j -
            (1 : Matrix (Fin n) (Fin n) (E ⊗[F] v.adicCompletion F)) i j =
            (g : E ⊗[F] v.adicCompletion F) * (s : E ⊗[F] v.adicCompletion F) := by
          rw [← hzi]
          simpa [Matrix.mulVec, dotProduct, Pi.single_apply, Matrix.one_apply] using hmv
        have hint := afsplit_IE_int v (s : E ⊗[F] v.adicCompletion F) s.2
        have e : (k : Matrix (Fin n) (Fin n) (Formalism.L2.Herm.intAf F E)) i j -
            (1 : Matrix (Fin n) (Fin n) (Formalism.L2.Herm.intAf F E)) i j =
            (g : Formalism.L2.Herm.intAf F E) * ⟨_, hint⟩ := by
          apply Subtype.ext
          show (((k : Matrix (Fin n) (Fin n) (Formalism.L2.Herm.intAf F E)) i j : Formalism.L2.Herm.intAf F E) :
              E ⊗[F] Formalism.L2.Herm.Af F) - (((1 : Matrix (Fin n) (Fin n) (Formalism.L2.Herm.intAf F E)) i j :
              Formalism.L2.Herm.intAf F E) : E ⊗[F] Formalism.L2.Herm.Af F) = _
          rw [hk, h1ij, rll_put_entry, hxij, ← nsmul_eq_mul, map_nsmul, nsmul_eq_mul]
          push_cast
          rfl
        rw [e]
        exact Ideal.mul_mem_right _ _ hgS
      apply Units.ext
      ext i j
      show Formalism.L2.DIV.resS F w.1 ((k : Matrix (Fin n) (Fin n) (Formalism.L2.Herm.intAf F E)) i j) =
        (1 : Matrix (Fin n) (Fin n) (Formalism.L2.DIV.kP w.1)) i j
      have h0 := (Formalism.L2.DIV.resS_eq_zero_iff w.1 _).mpr (hmem i j)
      rw [map_sub, sub_eq_zero] at h0
      rw [h0]
      rcases eq_or_ne i j with rfl | hij
      · rw [Matrix.one_apply_eq, Matrix.one_apply_eq, map_one]
      · rw [Matrix.one_apply_ne hij, Matrix.one_apply_ne hij, map_zero]
    · exact rll_put_red (n := n) v x hS w.1 hw
  refine Subgroup.mem_map.mpr ⟨rll_put n v x, (mem_levU hc n ST SG H).mpr ⟨hJ, ?_⟩, rll_put_self (n := n) v x⟩
  rw [hred]
  exact one_mem H
end Formalism.L2.Col
