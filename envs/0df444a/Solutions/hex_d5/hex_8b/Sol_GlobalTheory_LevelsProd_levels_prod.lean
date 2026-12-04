-- Prove2me | solution 1 for GlobalTheory.LevelsProd.levels_prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T14:37:55.046608+00:00
-- url     : https://prove2.me/submissions/261b1761-58c2-4692-a5fb-a4c305026180

import Mathlib
import Definitions.hex_99.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FactTypePrime
import Definitions.hex_65.hex_97.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LevelGroupActionEqZeroOfNoLift
import Definitions.hex_ca.hex_49.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LevelsReadOnProductPrimeFieldGL
import Theorems.hex_f9.hex_0c.Thm_GlobalTheory_LevelsProd_rx_apply
import Theorems.hex_95.hex_b5.Thm_GlobalTheory_LevelsProd_rx_conj
import Theorems.hex_28.hex_06.Thm_GlobalTheory_LevelsProd_memK_map
import Theorems.hex_58.hex_39.Thm_GlobalTheory_LevelsProd_sumK_map
import Theorems.hex_96.hex_2c.Thm_GlobalTheory_LevelsProd_rS_add_k_lt
import Theorems.hex_bf.hex_4d.Thm_GlobalTheory_LevelsProd_levels_entries
import Theorems.hex_f0.hex_1d.Thm_Formalism_BranchingDeterminantCap_VacLev_sharp
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_13.hex_16.Thm_GlobalTheory_Mem_Th_RecFun_RowIsom_injective
import Theorems.hex_e8.hex_f8.Thm_GlobalTheory_ProjComm_goodProjector_coeff_classFunction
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
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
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
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.LocalLattice.hermPairing_apply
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
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Cx Formalism.IndefR.Links
open Formalism.IndefR.Datum (InfFam)
open GlobalTheory.DefFree GlobalTheory.DefLift Polynomial
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LevelsProd
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] {R : RealDat D A Ks} {F : Face D A}
namespace GlobalTheory.LevelsProd
theorem _root_.solution : ∀ (D : D7) (G : Type) [Group G] [Fintype G] (Pl0 T : Type) (A : FamIn D.what₂.LL G Pl0 T D.R.m) (Ks : Type) [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks) (F : Face D A), R.IsGrp F → ∀ b : Bool, ∃ (Φ : G ≃* GProd D) (L₁ : D.nd.PlG 0 → GlobalTheory.BadShare.Lev (D.host.g 0) D.R.r) (L₂ : D.nd.PlG 1 → GlobalTheory.BadShare.Lev (D.host.g 1) D.R.r), (∀ g : G, g ∈ (F.lvl b).P ↔ (∀ v, (L₁ v).Mem ((Φ g).1 v)) ∧ ∀ v, (L₂ v).Mem ((Φ g).2 v)) ∧ (∀ g : (F.lvl b).P, D.what₂.embLL (((F.lvl b).ψ⁻¹ g : D.what₂.LLˣ) : D.what₂.LL) = (∏ v, (L₁ v).chi ((Φ g).1 v)) * ∏ v, (L₂ v).chi ((Φ g).2 v)) ∧ (∀ g : G, GlobalTheory.BadShare.AllUnip (Φ g).1 ∨ GlobalTheory.BadShare.AllUnip (Φ g).2 → ∃ (k : Fin 2) (PP : R.Pg), CharP (kP PP.1) (D.host.g k) ∧ IsNilpotent ((R.eG g PP).val - 1)) ∧ ∀ (g : G) (γ : G0g D.nd), (∀ v, γ ⟨0, v⟩ = (Φ g).1 v) → (∀ v, γ ⟨1, v⟩ = (Φ g).2 v) → D.what₂.embLL ((idemOf A.X).coeff g) = D.ntypes.e0.coeff γ := by
  intro D G _ _ Pl0 T A Ks _ _ _ R F hG b
  obtain ⟨-, -, hlev, hrec, -⟩ := hG
  obtain ⟨ψ0, π, hψ, hmem, hchi⟩ := levels_entries (R := R) (F := F) hlev b
  obtain ⟨eR, plg, iso, h1, -, h3⟩ := hrec
  have hne : ∀ k, Nonempty (D.nd.PlG k) := fun k => by
    have e1 := D.nd.card_PlG k
    have e2 := D.R.two_le_m
    have e3 := D.R.m_le_f
    unfold Ranks.f Ranks.n at e1
    exact Fintype.card_pos_iff.mp (by omega)

  have hR : ∀ (κ : Type) [CommRing κ] (u : GL (Fin D.R.r) κ),
      ((rx κ π u : GL (Fin D.R.r) κ) : Matrix (Fin D.R.r) (Fin D.R.r) κ) = fun a c => u.val (π a) (π c) :=
    fun κ _ u => funext fun a => funext fun c => rx_apply π u a c

  have hX : ∀ (g : G) (kv : (Σ k : Fin 2, D.nd.PlG k)),
      (fun a c => (R.eG g (plg kv)).val (π a) (π c)) = fun a c => iso kv ((eR g kv).val (π a) (π c)) := by
    intro g kv
    rw [h3]
    rfl

  have hψne : ∀ kv : (Σ k : Fin 2, D.nd.PlG k),
      ((ψ0 (plg kv).1).compAddMonoidHom (iso kv).toAddMonoidHom)⁻¹ ≠ 1 := by
    intro kv h
    apply hψ (plg kv).1 (plg kv).2
    ext x
    have := congrArg (fun χ : AddChar (ZMod (D.host.g kv.1)) ℂ => χ (-((iso kv).symm x))) h
    simpa using this
  have hmemG : ∀ g : G, g ∈ (F.lvl b).P ↔ ∀ kv : (Σ k : Fin 2, D.nd.PlG k),
      MemK b D.R.rS D.R.k (fun a c => (eR g kv).val (π a) (π c)) := by
    intro g
    have e : g ∈ (F.lvl b).P ↔ R.eG g ∈ (R.levR F b).H := by
      unfold RealDat.levR levPOf
      simp [Subgroup.mem_comap]
    refine (e.trans (hmem _)).trans (plg.forall_congr_right.symm.trans (forall_congr' fun kv => ?_))
    exact (Iff.of_eq (congrArg (MemK b D.R.rS D.R.k) (hX g kv))).trans (memK_map (iso kv) b D.R.rS D.R.k _)
  have hchiL : ∀ (p : ℕ) [Fact p.Prime] (L' : GlobalTheory.BadShare.Lev p D.R.r) (x : GL (Fin D.R.r) (ZMod p)),
      (∀ a, L'.co a = 1) → L'.chi x = L'.ψ (sumK L'.sharp L'.s L'.k x.val) := by
    intro p _ L' x hco
    unfold GlobalTheory.BadShare.Lev.chi GlobalTheory.BadShare.Lev.Edge sumK EdK
    congr 1
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
    rw [hco a, Units.val_one, one_mul]
  let L : ∀ k : Fin 2, D.nd.PlG k → GlobalTheory.BadShare.Lev (D.host.g k) D.R.r := fun k v =>
    { sharp := b, s := D.R.rS, k := D.R.k, hk := rS_add_k_lt D.R,
      ψ := ((ψ0 (plg ⟨k, v⟩).1).compAddMonoidHom (iso ⟨k, v⟩).toAddMonoidHom)⁻¹,
      hψ := hψne ⟨k, v⟩, co := fun _ => 1 }
  refine ⟨eR.trans (splitEq D π), L 0, L 1, ?_, ?_, ?_, ?_⟩
  · intro g
    rw [hmemG g, Sigma.forall, Fin.forall_fin_two]
    refine and_congr (forall_congr' fun v => ?_) (forall_congr' fun v => ?_)
    · show _ ↔ MemK b D.R.rS D.R.k (rx _ π (eR g ⟨0, v⟩)).val
      rw [hR]
    · show _ ↔ MemK b D.R.rS D.R.k (rx _ π (eR g ⟨1, v⟩)).val
      rw [hR]
  · rintro ⟨g, hg⟩
    have hg' : R.eG g ∈ (R.levR F b).H := by
      unfold RealDat.levR levPOf
      simpa [Subgroup.mem_comap] using hg
    have hl : ((R.levR F b).chi ⟨R.eG g, hg'⟩ : ℂ) = D.what₂.embLL (((F.lvl b).ψ ⟨g, hg⟩ : D.what₂.LLˣ) : D.what₂.LL) := by
      have hψg : ∀ x : (F.lvl b).P, (x : G) = g → (F.lvl b).ψ x = (F.lvl b).ψ ⟨g, hg⟩ := by
        rintro x rfl
        rfl
      unfold RealDat.levR levPOf
      rw [MonoidHom.comp_apply, MonoidHom.comp_apply,
        hψg (R.eG.symm.toMonoidHom.subgroupComap (F.lvl b).P ⟨R.eG g, hg'⟩) (R.eG.symm_apply_apply g)]
      rfl
    have hc := hchi (R.eG g) hg'
    rw [hl] at hc
    rw [MonoidHom.inv_apply, Units.val_inv_eq_inv_val, map_inv₀, hc, ← Finset.prod_inv_distrib,
      ← plg.prod_comp, Fintype.prod_sigma, Fin.prod_univ_two]
    congr 1
    · refine Finset.prod_congr rfl fun v _ => ?_
      rw [hchiL _ (L 0 v) _ (fun _ => rfl)]
      show _ = ((ψ0 (plg ⟨0, v⟩).1).compAddMonoidHom (iso ⟨0, v⟩).toAddMonoidHom)⁻¹
        (sumK b D.R.rS D.R.k (rx _ π (eR g ⟨0, v⟩)).val)
      rw [AddChar.inv_apply', AddChar.compAddMonoidHom_apply, hR, hX g ⟨0, v⟩, sumK_map]
      rfl
    · refine Finset.prod_congr rfl fun v _ => ?_
      rw [hchiL _ (L 1 v) _ (fun _ => rfl)]
      show _ = ((ψ0 (plg ⟨1, v⟩).1).compAddMonoidHom (iso ⟨1, v⟩).toAddMonoidHom)⁻¹
        (sumK b D.R.rS D.R.k (rx _ π (eR g ⟨1, v⟩)).val)
      rw [AddChar.inv_apply', AddChar.compAddMonoidHom_apply, hR, hX g ⟨1, v⟩, sumK_map]
      rfl
  · intro g hU
    have key : ∀ kv : (Σ k : Fin 2, D.nd.PlG k), IsNilpotent ((rx _ π (eR g kv)).val - 1) →
        CharP (kP (plg kv).1) (D.host.g kv.1) ∧ IsNilpotent ((R.eG g (plg kv)).val - 1) := by
      intro kv hN
      refine ⟨charP_of_injective_ringHom (f := (iso kv : ZMod (D.host.g kv.1) →+* kP (plg kv).1)) (iso kv).injective _, ?_⟩
      have hN2 : IsNilpotent ((eR g kv).val - 1) := by
        have e1 : (rx _ π (eR g kv)).val - 1 =
            Matrix.reindexAlgEquiv (ZMod (D.host.g kv.1)) (ZMod (D.host.g kv.1)) π.symm ((eR g kv).val - 1) := by
          rw [map_sub, map_one]
          rfl
        rw [e1] at hN
        simpa using hN.map (Matrix.reindexAlgEquiv (ZMod (D.host.g kv.1)) (ZMod (D.host.g kv.1)) π.symm).symm
      have e2 : (R.eG g (plg kv)).val - 1 = (iso kv : ZMod (D.host.g kv.1) →+* kP (plg kv).1).mapMatrix ((eR g kv).val - 1) := by
        rw [map_sub, map_one, h3]
        rfl
      rw [e2]
      exact hN2.map _
    rcases hU with hU | hU
    · obtain ⟨v⟩ := hne 0
      obtain ⟨hc, hn⟩ := key ⟨0, v⟩ (hU v)
      exact ⟨0, plg ⟨0, v⟩, hc, hn⟩
    · obtain ⟨v⟩ := hne 1
      obtain ⟨hc, hn⟩ := key ⟨1, v⟩ (hU v)
      exact ⟨1, plg ⟨1, v⟩, hc, hn⟩
  · intro g γ hγ1 hγ2
    rw [h1 g]
    have hc : ∀ kv : (Σ k : Fin 2, D.nd.PlG k),
        ∃ c : GL (Fin D.R.r) (ZMod (D.host.g kv.1)), ∀ u, rx _ π u = c * u * c⁻¹ := fun kv => rx_conj π
    choose C hC using hc
    have hk : ∀ k (v : D.nd.PlG k), γ ⟨k, v⟩ = C ⟨k, v⟩ * eR g ⟨k, v⟩ * (C ⟨k, v⟩)⁻¹ := by
      rw [Fin.forall_fin_two]
      refine ⟨fun v => ?_, fun v => ?_⟩
      · rw [hγ1 v, ← hC]
        rfl
      · rw [hγ2 v, ← hC]
        rfl
    have hγ : γ = (C : G0g D.nd) * eR g * C⁻¹ := funext fun kv => hk kv.1 kv.2
    rw [hγ, GlobalTheory.ProjComm.goodProjector_coeff_classFunction]
end GlobalTheory.LevelsProd
