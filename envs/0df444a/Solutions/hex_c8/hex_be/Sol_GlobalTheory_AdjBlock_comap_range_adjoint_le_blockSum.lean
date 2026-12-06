-- Prove2me | solution 1 for GlobalTheory.AdjBlock.comap_range_adjoint_le_blockSum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T20:46:58.673522+00:00
-- url     : https://prove2.me/submissions/47a56afa-14e0-46cc-9921-bb11aebf5430

import Mathlib
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_0f.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ClassPresBasic
import Definitions.hex_12.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NormalFamilyOrthogonalDecomposition
import Definitions.hex_8b.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComapRangeAdjointLeBlockSum
import Theorems.hex_19.hex_4e.Thm_GlobalTheory_AdjBlock_injective_of_li
import Theorems.hex_22.hex_a8.Thm_GlobalTheory_AdjBlock_exists_cx
import Theorems.hex_63.hex_ee.Thm_GlobalTheory_AdjBlock_ext_of_span
import Theorems.hex_01.hex_7b.Thm_GlobalTheory_AdjBlock_comap_eigSum_le
import Theorems.hex_c6.hex_f6.Thm_GlobalTheory_AdjBlock_coeff_heckePolyOf
import Theorems.hex_ff.hex_f8.Thm_GlobalTheory_AdjBlock_natDegree_heckePolyOf
import Theorems.hex_29.hex_02.Thm_GlobalTheory_AdjBlock_heckePolyOf_eigOf
import Theorems.hex_ec.hex_7a.Thm_GlobalTheory_AdjBlock_blocks_spec
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_23.hex_2b.Thm_Formalism_L2_Col_LocOp_adjoint
import Theorems.hex_7e.hex_a0.Thm_Formalism_L2_Col_eigAt_le
import Theorems.hex_07.hex_17.Thm_Formalism_L2_Col_hasBlocks_map
import Theorems.hex_6d.hex_fe.Thm_Formalism_L2_Col_map_blockPoly
import Theorems.hex_b8.hex_75.Thm_Formalism_L2_Col_mem_eigAt_of_forall_apply
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_70.hex_01.Thm_GlobalTheory_NormalFamily_maxGenEigenspace_eq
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
import Theorems.hex_fb.hex_fe.Thm_Reformulated_AutPerF_AcrisZero_map_map
import Theorems.hex_80.hex_66.Thm_Reformulated_AutPerF_Acris_map_map
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_05.hex_9b.Thm_Reformulated_AutPerF_AinfInv_map_map
import Theorems.hex_8e.hex_96.Thm_Reformulated_AutPerF_Ainf_map_map
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_0e.hex_c4.Thm_Reformulated_AutPerF_BcrisPlus_map_map
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_79.hex_f6.Thm_Reformulated_AutPerF_Bcris_map_map
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_fb.hex_8f.Thm_Reformulated_AutPerF_BdR_map_map
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_93.hex_55.Thm_Reformulated_AutPerF_Bst_map_map
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_3c.hex_9b.Thm_Reformulated_AutPerF_PFlat_map_map
import Theorems.hex_82.hex_bd.Thm_Reformulated_AutPerF_Tilt_map_map
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_d8.hex_d6.Thm_Reformulated_AutPerF_tateModule_map_map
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
noncomputable section
open Polynomial Formalism.L2 Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links
open GlobalTheory GlobalTheory.AdjBlock
variable {K V H E Pl : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  {σ : K →+* ℂ} {j : V →ₛₗ[σ] H} {ι : Type} [Fintype ι] {b : Module.Basis ι K V}
namespace GlobalTheory.AdjBlock
theorem _root_.solution (hli : LinearIndependent ℂ fun i => j (b i))
    (hsp : Submodule.span ℂ (Set.range j) = ⊤) {op : Pl × ℕ → Module.End K V} (hc : Col.PairComm op)
    (hs : Col.SplitOver op) {n r t : ℕ} {q : Pl → ℕ} (hq : ∀ P, 0 < q P) {bl : List (Pl → K)}
    (hn : n = r + bl.length * t) (h0 : ∀ P, op (P, 0) = 1) (hz : ∀ P k, n < k → op (P, k) = 0)
    (Θ : H →ₗ[ℂ] E) {T : Pl × ℕ → Module.End ℂ E} (hT0 : ∀ P, T (P, 0) = 1) (hTc : Col.PairComm T)
    (hTn : ∀ i, Commute (T i) (LinearMap.adjoint (T i))) (s : Pl → ℂ)
    (hup : ∀ (c : Pl × ℕ → ℂ) (e : E), (∀ i, T i e = c i • e) → ∀ P k, 1 ≤ k → k ≤ n → ∀ U : Module.End ℂ H,
      (∀ v, U (j v) = j (op (P, k) v)) → U (LinearMap.adjoint Θ e) =
        eigOf (q P) ((Col.heckePoly r q c P).comp (C (s P) * X) *
          ((bl.map fun ν => Col.blockPoly (ν P) (q P) t).prod).map σ) k • LinearMap.adjoint Θ e) :
    (LinearMap.range (LinearMap.adjoint Θ)).comap j ≤ Col.blockSum n q t bl op := by
  choose U hU using fun i => exists_cx hli hsp (op i)
  have hd : (Col.eigSum U (Col.HasBlocks n q t (bl.map fun ν P => σ (ν P)))).comap j ≤
      Col.eigSum op (Col.HasBlocks n q t bl) :=
    comap_eigSum_le (injective_of_li hli) hsp hU hc hs fun x hx => (Col.hasBlocks_map σ n q t bl x).1 hx
  refine le_trans (Submodule.comap_mono ?_) hd
  have htop : ⨆ c, Col.eigAt T c = ⊤ :=
    Col.iSup_eigAt_eq_top hTc fun i => Module.End.iSup_maxGenEigenspace_eq_top (T i)
  rw [LinearMap.range_eq_map, ← htop, Submodule.map_iSup]
  refine iSup_le fun c => ?_
  rintro _ ⟨e, he, rfl⟩
  by_cases he0 : e = 0
  · rw [he0, map_zero]; exact Submodule.zero_mem _
  have hce : ∀ i, T i e = c i • e := fun i => by
    have := Col.eigAt_le T c i he
    rwa [NormalFamily.maxGenEigenspace_eq (hTn i), Module.End.mem_eigenspace_iff] at this
  have hc0 : ∀ P, c (P, 0) = 1 := fun P => by
    have := hce (P, 0)
    rw [hT0, Module.End.one_apply] at this
    exact smul_left_injective ℂ he0 (by simpa using this.symm)
  obtain ⟨g, hg⟩ : ∃ g : Pl → ℂ[X], ∀ P, g P = (Col.heckePoly r q c P).comp (C (s P) * X) *
    ((bl.map fun ν => Col.blockPoly (ν P) (q P) t).prod).map σ := ⟨_, fun _ => rfl⟩
  have hdeg : ∀ P, (g P).natDegree ≤ n := fun P => by
    rw [hg]
    refine natDegree_mul_le.trans ?_
    rw [hn]
    refine add_le_add (natDegree_comp_le.trans ?_) (natDegree_map_le.trans (blocks_spec bl P _ t).1)
    have h1 : (C (s P) * X).natDegree ≤ 1 := by compute_degree
    exact (Nat.mul_le_mul (natDegree_heckePolyOf _ _ _) h1).trans (by simp)
  have hg0 : ∀ P, (g P).coeff 0 = 1 := fun P => by
    rw [hg, mul_coeff_zero, coeff_map, (blocks_spec bl P _ t).2, map_one, mul_one, coeff_zero_eq_eval_zero, eval_comp]
    simp only [eval_mul, eval_C, eval_X, mul_zero]
    rw [← coeff_zero_eq_eval_zero, Col.heckePoly, coeff_heckePolyOf, if_pos (Nat.zero_le _), hc0]
    simp
  refine Col.eigAt_le_eigSum (x := fun i => eigOf (q i.1) (g i.1) i.2) (fun P => ?_)
    (Col.mem_eigAt_of_forall_apply ?_)
  · show _ ∣ Col.heckePolyOf n (q P) (eigOf (q P) (g P))
    rw [heckePolyOf_eigOf (hq P) (hdeg P)]
    refine Dvd.intro_left ((Col.heckePoly r q c P).comp (C (s P) * X)) ?_
    simp only [hg, Polynomial.map_list_prod, List.map_map, Function.comp_def, Col.map_blockPoly]
  · rintro ⟨P, k⟩
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · have : U (P, 0) = 1 := ext_of_span hsp fun v => by rw [hU, h0]; rfl
      rw [this]
      simp [eigOf, hg0]
    · by_cases hkn : k ≤ n
      · show _ = eigOf (q P) (g P) k • _
        rw [hg]
        exact hup c e hce P k hk hkn _ (hU _)
      · have : U (P, k) = 0 := ext_of_span hsp fun v => by rw [hU, hz P k (by omega)]; simp
        rw [this]
        simp [eigOf, coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hdeg P) (not_le.1 hkn))]
end GlobalTheory.AdjBlock
