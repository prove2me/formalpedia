-- Prove2me | solution 1 for GlobalTheory.PlaceTensor.SplitProduct.isPure_of_facts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T12:54:13.607269+00:00
-- url     : https://prove2.me/submissions/1b8b4492-4012-451e-81ef-0750ce975ed1

import Mathlib
import Definitions.hex_a2.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RestrictedTensorBasePointNormSq
import Definitions.hex_ae.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIntOv
import Definitions.hex_ae.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_RealIdemMulOfReal
import Definitions.hex_f7.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOrEqOfPlaceIdem
import Definitions.hex_38.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SingleMulSingle
import Theorems.hex_b3.hex_06.Thm_GlobalTheory_PlaceTensor_SplitProduct_attach_kill
import Theorems.hex_8f.hex_9f.Thm_GlobalTheory_PlaceTensor_SplitProduct_attach_orth
import Theorems.hex_02.hex_41.Thm_GlobalTheory_PlaceTensor_SplitProduct_split_attach
import Theorems.hex_ad.hex_6a.Thm_GlobalTheory_PlaceTensor_SplitProduct_split_attach_conj
import Theorems.hex_d4.hex_bd.Thm_GlobalTheory_PlaceTensor_SplitProduct_smul_sum_single
import Theorems.hex_bd.hex_f7.Thm_GlobalTheory_PlaceTensor_SplitProduct_smul_sum_zero
import Theorems.hex_63.hex_4d.Thm_GlobalTheory_PlaceTensor_SplitProduct_addChar_sum
import Theorems.hex_f9.hex_2c.Thm_GlobalTheory_PlaceTensor_SplitProduct_prodHalf_update
import Theorems.hex_b3.hex_32.Thm_GlobalTheory_PlaceTensor_SplitProduct_isFam_update
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_72.hex_44.Thm_GlobalTheory_AdelicU_IsModerate_add
import Theorems.hex_ff.hex_1a.Thm_GlobalTheory_AdelicU_IsModerate_smul
import Theorems.hex_29.hex_10.Thm_GlobalTheory_AdelicU_ModerateGrowth_add
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_cf.hex_f9.Thm_GlobalTheory_LocalNormBound_main
import Theorems.hex_5f.hex_fd.Thm_GlobalTheory_MiscellaneousLemmas_main
import Theorems.hex_57.hex_17.Thm_GlobalTheory_NatMulMemUnitaryExistence_main
import Theorems.hex_91.hex_5f.Thm_GlobalTheory_PlaceModelSum_IsOrthSum_idem
import Theorems.hex_58.hex_fc.Thm_GlobalTheory_PlaceModelSum_idem_smul_latO
import Theorems.hex_89.hex_9e.Thm_GlobalTheory_PlaceModel_isHalf_iff
import Theorems.hex_7b.hex_6d.Thm_GlobalTheory_PlaceModel_symplO_smul
import Theorems.hex_87.hex_71.Thm_GlobalTheory_PlaceTensor_wAt_eq_smul
import Theorems.hex_c3.hex_b5.Thm_GlobalTheory_ProductLeftMaps_main
import Theorems.hex_ed.hex_4f.Thm_GlobalTheory_SplitHecke_IntM_add
import Theorems.hex_86.hex_11.Thm_GlobalTheory_SplitScalar_heisO_zero
import Theorems.hex_4a.hex_ba.Thm_GlobalTheory_SplitScalar_infPart_splitIdem
import Theorems.hex_a6.hex_d2.Thm_GlobalTheory_SplitScalar_isHalf_iff
import Theorems.hex_24.hex_75.Thm_GlobalTheory_SplitScalar_symplO_smul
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
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on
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
attribute [local simp] GlobalTheory.AdelicU.heightGL_one
attribute [local simp] GlobalTheory.AdelicU.height_one
attribute [local simp] GlobalTheory.AdelicU.infEmb_tmul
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.IndefiniteRowSideFullHecke.RestrictedTensorSplitting GlobalTheory.PlaceTensor
open scoped TensorProduct ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.PlaceTensor GlobalTheory.PlaceTensor.SplitProduct
variable {D : D7}
set_option maxHeartbeats 2000000
namespace GlobalTheory.PlaceTensor.SplitProduct
theorem _root_.solution (D : D7) (ψ : AddChar (AF D.host.F) ℂ) (θ : InfFam D) (S T : HSp D)
    (sS : D.what₂.Tau → Matrix (Fin S.rank) (Fin S.rank) ℂ) (sT : D.what₂.Tau → Matrix (Fin T.rank) (Fin T.rank) ℂ)
    (ΛS : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E)) (ΛT : Submodule (𝓞 D.host.E) (Fin T.rank → D.host.E))
    (f₀ : WO S T → ℂ) (μ : Measure (WO S T)) (𝓕 : Set (WO S T))
    (hpure0 : IsPure ψ θ S T sS sT ΛS ΛT μ 𝓕 f₀ (fun _ => f₀) f₀)
    (hheis : ∀ (x : Place D → WO S T → ℂ) (f : WO S T → ℂ), IsPure ψ θ S T sS sT ΛS ΛT μ 𝓕 f₀ x f →
      ∀ w : WO S T, IsPure ψ θ S T sS sT ΛS ΛT μ 𝓕 f₀ (fun p => heisO ψ S T (wAt p w) (x p)) (heisO ψ S T w f))
    (hlin : ∀ (x y z : Place D → WO S T → ℂ) (f g : WO S T → ℂ) (q : Place D) (c : ℂ),
      IsPure ψ θ S T sS sT ΛS ΛT μ 𝓕 f₀ x f → IsPure ψ θ S T sS sT ΛS ΛT μ 𝓕 f₀ y g → (∀ p, p ≠ q → y p = x p) →
      (∀ p, p ≠ q → z p = x p) → z q = c • x q + y q → IsPure ψ θ S T sS sT ΛS ΛT μ 𝓕 f₀ z (c • f + g))
    (hwave : ∀ a : AE D, a * a = a → a * cA D a = 0 → infPart D a = 0 →
      (∀ x y : WO S T, IsHalf a x → IsHalf (cA D a) y → ∀ (Tm : (WO S T → ℂ) →ₗ[ℂ] (WO S T → ℂ)),
        IsPlaceModel ψ (symplO S T) (heisO ψ S T) a (latO S T ΛS ΛT fun _ => True) 1 f₀ Tm →
        Tm (wave ψ S T (latO S T ΛS ΛT fun _ => True) a x y) = heisO ψ S T y (heisO ψ S T x f₀)) ∧
      ∀ Φ, IsSBHalf a (latO S T ΛS ΛT fun _ => True) Φ →
        Φ ∈ Submodule.span ℂ {G | ∃ x y : WO S T, IsHalf a x ∧ IsHalf (cA D a) y ∧
          G = wave ψ S T (latO S T ΛS ΛT fun _ => True) a x y})
    (ι : Type) (s : Finset ι) (v : ι → FinPl D) (a : ι → AE D)
    (ha : ∀ i ∈ s, IsSplitIdem D (a i) ∧ a i + cA D (a i) = idem D (.inl (v i))) (hv : Set.InjOn v s)
    (Φ : ι → WO S T → ℂ) (hΦ : ∀ i ∈ s, IsSBHalf (a i) (latO S T ΛS ΛT fun _ => True) (Φ i))
    (x : Place D → WO S T → ℂ) (f Ψ : WO S T → ℂ)
    (hx : ∀ i ∈ s, IsThetaAt ψ (symplO S T) (heisO ψ S T) (a i) (latO S T ΛS ΛT fun _ => True) 1 f₀ (Φ i)
      (x (.inl (v i))))
    (hxo : ∀ p, (∀ i ∈ s, p ≠ .inl (v i)) → x p = f₀)
    (hΨ1 : ∀ t, IsHalf (∑ i ∈ s, a i) t → Ψ t = ∏ i ∈ s, Φ i (a i • t))
    (hΨ0 : ∀ t, ¬ IsHalf (∑ i ∈ s, a i) t → Ψ t = 0)
    (hf : IsThetaAt ψ (symplO S T) (heisO ψ S T) (∑ i ∈ s, a i) (latO S T ΛS ΛT fun _ => True) 1 f₀ Ψ f) :
    IsPure ψ θ S T sS sT ΛS ΛT μ 𝓕 f₀ x f := by
  classical

  have A1 : ∀ i ∈ s, a i * idem D (.inl (v i)) = a i := fun i hi => split_attach (ha i hi).1 (ha i hi).2
  have A2 : ∀ i ∈ s, cA D (a i) * idem D (.inl (v i)) = cA D (a i) := fun i hi =>
    split_attach_conj (ha i hi).1 (ha i hi).2
  have vne : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → v i ≠ v j := fun i hi j hj hij e => hij (hv hi hj e)
  have hAa : ∀ i ∈ s, (∑ j ∈ s, a j) * a i = a i := by
    intro i hi
    rw [Finset.sum_mul, Finset.sum_eq_single i
      (fun j hj hji => attach_orth (A1 j hj) (A1 i hi) (vne j hj i hi hji)) (fun h => (h hi).elim), (ha i hi).1.1]
  have hAc : ∀ i ∈ s, (∑ j ∈ s, a j) * cA D (a i) = 0 := by
    intro i hi
    rw [Finset.sum_mul]
    refine Finset.sum_eq_zero fun j hj => ?_
    by_cases hji : j = i
    · subst hji
      exact (ha j hj).1.2.1
    · exact attach_orth (A1 j hj) (A2 i hi) (vne j hj i hi hji)
  have hcAc : ∀ i ∈ s, cA D (∑ j ∈ s, a j) * cA D (a i) = cA D (a i) := by
    intro i hi
    rw [map_sum, Finset.sum_mul, Finset.sum_eq_single i
      (fun j hj hji => attach_orth (A2 j hj) (A2 i hi) (vne j hj i hi hji)) (fun h => (h hi).elim),
      ← RingHom.map_mul, (ha i hi).1.1]
  have hAA : (∑ j ∈ s, a j) * (∑ j ∈ s, a j) = ∑ j ∈ s, a j := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl hAa
  have hAcA : (∑ j ∈ s, a j) * cA D (∑ j ∈ s, a j) = 0 := by
    rw [map_sum, Finset.mul_sum]
    exact Finset.sum_eq_zero hAc
  have hAinf : infPart D (∑ j ∈ s, a j) = 0 := by
    rw [map_sum]
    exact Finset.sum_eq_zero fun j hj => GlobalTheory.SplitScalar.infPart_splitIdem (ha j hj).1
  have wsp : ∀ i ∈ s, _ := fun i hi =>
    hwave (a i) (ha i hi).1.1 (ha i hi).1.2.1 (GlobalTheory.SplitScalar.infPart_splitIdem (ha i hi).1)
  have wspA := hwave (∑ j ∈ s, a j) hAA hAcA hAinf

  obtain ⟨⟨Tm0, hTm0⟩, hfT⟩ := hf
  have hfeq : f = Tm0 Ψ := hfT Tm0 hTm0
  have hmod : ∀ i, ∃ Tm : (WO S T → ℂ) →ₗ[ℂ] (WO S T → ℂ), i ∈ s →
      IsPlaceModel ψ (symplO S T) (heisO ψ S T) (a i) (latO S T ΛS ΛT fun _ => True) 1 f₀ Tm := by
    intro i
    by_cases hi : i ∈ s
    · obtain ⟨⟨Tm, hTm⟩, -⟩ := hx i hi
      exact ⟨Tm, fun _ => hTm⟩
    · exact ⟨0, fun h => (hi h).elim⟩
  choose Tmi hTmi using hmod

  have base : ∀ (Φ' : ι → WO S T → ℂ) (x' : Place D → WO S T → ℂ),
      (∀ i ∈ s, ∃ xi yi, IsHalf (a i) xi ∧ IsHalf (cA D (a i)) yi ∧
        Φ' i = wave ψ S T (latO S T ΛS ΛT fun _ => True) (a i) xi yi) →
      IsFam s v f₀ Tmi Φ' x' →
      IsPure ψ θ S T sS sT ΛS ΛT μ 𝓕 f₀ x' (Tm0 (prodHalf s a Φ')) := by
    intro Φ' x' hw hfam
    have hxy : ∀ i, ∃ p : WO S T × WO S T, i ∈ s → IsHalf (a i) p.1 ∧ IsHalf (cA D (a i)) p.2 ∧
        Φ' i = wave ψ S T (latO S T ΛS ΛT fun _ => True) (a i) p.1 p.2 := by
      intro i
      by_cases hi : i ∈ s
      · obtain ⟨xi, yi, h⟩ := hw i hi
        exact ⟨(xi, yi), fun _ => h⟩
      · exact ⟨0, fun h => (hi h).elim⟩
    choose xy hxy using hxy
    have hX : ∀ i ∈ s, a i • (xy i).1 = (xy i).1 := fun i hi =>
      (GlobalTheory.SplitScalar.isHalf_iff _ _).1 (hxy i hi).1
    have hY : ∀ i ∈ s, cA D (a i) • (xy i).2 = (xy i).2 := fun i hi =>
      (GlobalTheory.SplitScalar.isHalf_iff _ _).1 (hxy i hi).2.1
    have hAX : (∑ j ∈ s, a j) • ∑ i ∈ s, (xy i).1 = ∑ i ∈ s, (xy i).1 := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [← hX i hi, smul_smul, hAa i hi]
    have hAY : cA D (∑ j ∈ s, a j) • ∑ i ∈ s, (xy i).2 = ∑ i ∈ s, (xy i).2 := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [← hY i hi, smul_smul, hcAc i hi]
    have haX : ∀ i ∈ s, a i • ∑ j ∈ s, (xy j).1 = (xy i).1 := fun i hi =>
      smul_sum_single s (a i) a (fun j => (xy j).1) hX hi (ha i hi).1.1
        (fun j hj hji => attach_orth (A1 i hi) (A1 j hj) (vne i hi j hj (Ne.symm hji)))
    have hplX : ∀ i ∈ s, wAt (.inl (v i)) (∑ j ∈ s, (xy j).1) = (xy i).1 := fun i hi =>
      (wAt_eq_smul _ _).trans (smul_sum_single s _ a (fun j => (xy j).1) hX hi (by rw [mul_comm, A1 i hi])
        (fun j hj hji => attach_kill (A1 j hj) (fun e => vne j hj i hi hji (Sum.inl_injective e).symm)))
    have hplY : ∀ i ∈ s, wAt (.inl (v i)) (∑ j ∈ s, (xy j).2) = (xy i).2 := fun i hi =>
      (wAt_eq_smul _ _).trans (smul_sum_single s _ (fun j => cA D (a j)) (fun j => (xy j).2) hY hi
        (by rw [mul_comm, A2 i hi])
        (fun j hj hji => attach_kill (A2 j hj) (fun e => vne j hj i hi hji (Sum.inl_injective e).symm)))
    have hoffX : ∀ p, (∀ i ∈ s, p ≠ .inl (v i)) → wAt p (∑ j ∈ s, (xy j).1) = 0 := fun p hp =>
      (wAt_eq_smul _ _).trans (smul_sum_zero s _ a (fun j => (xy j).1) hX fun j hj => attach_kill (A1 j hj) (hp j hj))
    have hoffY : ∀ p, (∀ i ∈ s, p ≠ .inl (v i)) → wAt p (∑ j ∈ s, (xy j).2) = 0 := fun p hp =>
      (wAt_eq_smul _ _).trans (smul_sum_zero s _ (fun j => cA D (a j)) (fun j => (xy j).2) hY
        fun j hj => attach_kill (A2 j hj) (hp j hj))

    have hΨw : prodHalf s a Φ' = wave ψ S T (latO S T ΛS ΛT fun _ => True) (∑ j ∈ s, a j)
        (∑ i ∈ s, (xy i).1) (∑ i ∈ s, (xy i).2) := by
      funext t
      have hprod : ∏ i ∈ s, Φ' i (a i • t) = ∏ i ∈ s, wave ψ S T (latO S T ΛS ΛT fun _ => True) (a i)
          (xy i).1 (xy i).2 (a i • t) := Finset.prod_congr rfl fun i hi => by rw [(hxy i hi).2.2]
      by_cases ht : IsHalf (∑ j ∈ s, a j) t
      · rw [prodHalf, if_pos ht, hprod]
        simp only [wave]
        rw [Finset.prod_mul_distrib]
        congr 1
        · rw [← addChar_sum, show symplO S T t (∑ i ∈ s, (xy i).2) = ∑ i ∈ s, symplO S T t (xy i).2 from
            map_sum (GlobalTheory.LatVac.symplHom S T t) _ _]
          congr 1
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [GlobalTheory.SplitScalar.symplO_smul, hY i hi]
        · have ht' := (GlobalTheory.SplitScalar.isHalf_iff _ _).1 ht
          have hsum : t + ∑ i ∈ s, (xy i).1 = ∑ i ∈ s, (a i • t + (xy i).1) := by
            rw [Finset.sum_add_distrib, ← Finset.sum_smul, ht']
          have hhalf : ∀ i ∈ s, IsHalf (a i) (a i • t + (xy i).1) := fun i hi =>
            (GlobalTheory.SplitScalar.isHalf_iff _ _).2 (by rw [smul_add, smul_smul, (ha i hi).1.1, hX i hi])
          have hhalfA : IsHalf (∑ j ∈ s, a j) (t + ∑ i ∈ s, (xy i).1) :=
            (GlobalTheory.SplitScalar.isHalf_iff _ _).2 (by rw [smul_add, ht', hAX])
          simp only [halfInd]
          by_cases hall : ∀ i ∈ s, a i • t + (xy i).1 ∈ latO S T ΛS ΛT fun _ => True
          · rw [Finset.prod_eq_one fun i hi => if_pos ⟨hall i hi, hhalf i hi⟩,
              if_pos ⟨hsum ▸ AddSubgroup.sum_mem _ hall, hhalfA⟩]
          · push_neg at hall
            obtain ⟨i, hi, hni⟩ := hall
            rw [Finset.prod_eq_zero hi (if_neg fun h => hni h.1), if_neg fun h => hni ?_]
            have := GlobalTheory.PlaceModelSum.idem_smul_latO (ha i hi).1.1 h.1
            rwa [smul_add, haX i hi] at this
      · rw [prodHalf, if_neg ht]
        simp only [wave, halfInd]
        rw [if_neg, mul_zero]
        rintro ⟨-, h2⟩
        apply ht
        refine (GlobalTheory.SplitScalar.isHalf_iff _ _).2 ?_
        have := (GlobalTheory.SplitScalar.isHalf_iff _ _).1 h2
        rw [smul_add, hAX] at this
        exact add_right_cancel this
    have hT0 := wspA.1 _ _ ((GlobalTheory.SplitScalar.isHalf_iff _ _).2 hAX) ((GlobalTheory.SplitScalar.isHalf_iff _ _).2 hAY) Tm0 hTm0
    have hP := hheis _ _ (hheis _ _ hpure0 (∑ i ∈ s, (xy i).1)) (∑ i ∈ s, (xy i).2)
    have hx' : x' = fun p => heisO ψ S T (wAt p (∑ i ∈ s, (xy i).2))
        (heisO ψ S T (wAt p (∑ i ∈ s, (xy i).1)) f₀) := by
      funext p
      by_cases hp : ∃ i ∈ s, p = .inl (v i)
      · obtain ⟨i, hi, rfl⟩ := hp
        rw [hfam.1 i hi, (hxy i hi).2.2, hplX i hi, hplY i hi]
        exact (wsp i hi).1 _ _ (hxy i hi).1 (hxy i hi).2.1 (Tmi i) (hTmi i hi)
      · push_neg at hp
        rw [hfam.2 p hp, hoffX p hp, hoffY p hp, GlobalTheory.SplitScalar.heisO_zero, GlobalTheory.SplitScalar.heisO_zero]
    rw [hΨw, hT0, hx']
    exact hP

  have main : ∀ (s' : Finset ι) (Φ' : ι → WO S T → ℂ) (x' : Place D → WO S T → ℂ),
      (∀ i ∈ s, i ∉ s' → ∃ xi yi, IsHalf (a i) xi ∧ IsHalf (cA D (a i)) yi ∧
        Φ' i = wave ψ S T (latO S T ΛS ΛT fun _ => True) (a i) xi yi) →
      (∀ i ∈ s, i ∈ s' → Φ' i ∈ Submodule.span ℂ {G | ∃ xi yi : WO S T, IsHalf (a i) xi ∧
        IsHalf (cA D (a i)) yi ∧ G = wave ψ S T (latO S T ΛS ΛT fun _ => True) (a i) xi yi}) →
      IsFam s v f₀ Tmi Φ' x' →
      IsPure ψ θ S T sS sT ΛS ΛT μ 𝓕 f₀ x' (Tm0 (prodHalf s a Φ')) := by
    intro s'
    induction s' using Finset.induction_on with
    | empty => exact fun Φ' x' hw _ hfam => base Φ' x' (fun i hi => hw i hi (Finset.notMem_empty i)) hfam
    | insert j s' hj ih =>
      intro Φ' x' hw hsp hfam
      by_cases hjs : j ∈ s
      · have lin : ∀ (c : ℂ) (g h : WO S T → ℂ),
            (∀ x'', IsFam s v f₀ Tmi (Function.update Φ' j g) x'' →
              IsPure ψ θ S T sS sT ΛS ΛT μ 𝓕 f₀ x'' (Tm0 (prodHalf s a (Function.update Φ' j g)))) →
            (∀ x'', IsFam s v f₀ Tmi (Function.update Φ' j h) x'' →
              IsPure ψ θ S T sS sT ΛS ΛT μ 𝓕 f₀ x'' (Tm0 (prodHalf s a (Function.update Φ' j h)))) →
            ∀ x'', IsFam s v f₀ Tmi (Function.update Φ' j (c • g + h)) x'' →
              IsPure ψ θ S T sS sT ΛS ΛT μ 𝓕 f₀ x'' (Tm0 (prodHalf s a (Function.update Φ' j (c • g + h)))) := by
          intro c g h Pg Ph x'' hx''
          have hg := Pg _ (isFam_update hv hjs hx'' g)
          have hh := Ph _ (isFam_update hv hjs hx'' h)
          have := hlin _ _ x'' _ _ (.inl (v j)) c hg hh
            (fun p hp => by rw [Function.update_of_ne hp, Function.update_of_ne hp])
            (fun p hp => by rw [Function.update_of_ne hp])
            (by rw [hx''.1 j hjs, Function.update_self, Function.update_self, Function.update_self, map_add,
              map_smul])
          rwa [prodHalf_update s a Φ' hjs, map_add, map_smul]
        have hmem : ∀ G, G ∈ {G | ∃ xi yi : WO S T, IsHalf (a j) xi ∧ IsHalf (cA D (a j)) yi ∧
            G = wave ψ S T (latO S T ΛS ΛT fun _ => True) (a j) xi yi} →
            ∀ x'', IsFam s v f₀ Tmi (Function.update Φ' j G) x'' →
              IsPure ψ θ S T sS sT ΛS ΛT μ 𝓕 f₀ x'' (Tm0 (prodHalf s a (Function.update Φ' j G))) := by
          intro G hG x'' hx''
          refine ih _ x'' (fun i hi his => ?_) (fun i hi his => ?_) hx''
          · by_cases hij : i = j
            · subst hij
              rw [Function.update_self]
              exact hG
            · rw [Function.update_of_ne hij]
              exact hw i hi fun h => by
                rcases Finset.mem_insert.1 h with h | h
                · exact hij h
                · exact his h
          · have hij : i ≠ j := fun e => hj (e ▸ his)
            rw [Function.update_of_ne hij]
            exact hsp i hi (Finset.mem_insert_of_mem his)
        have key : ∀ G ∈ Submodule.span ℂ {G | ∃ xi yi : WO S T, IsHalf (a j) xi ∧ IsHalf (cA D (a j)) yi ∧
            G = wave ψ S T (latO S T ΛS ΛT fun _ => True) (a j) xi yi},
            ∀ x'', IsFam s v f₀ Tmi (Function.update Φ' j G) x'' →
              IsPure ψ θ S T sS sT ΛS ΛT μ 𝓕 f₀ x'' (Tm0 (prodHalf s a (Function.update Φ' j G))) := by
          intro G hG
          induction hG using Submodule.span_induction with
          | mem G hG => exact hmem G hG
          | zero =>
            have h0 : wave ψ S T (latO S T ΛS ΛT fun _ => True) (a j) 0 0 ∈ {G | ∃ xi yi : WO S T,
                IsHalf (a j) xi ∧ IsHalf (cA D (a j)) yi ∧
                G = wave ψ S T (latO S T ΛS ΛT fun _ => True) (a j) xi yi} :=
              ⟨0, 0, fun _ _ => by simp, fun _ _ => by simp, rfl⟩
            have := lin (-1) _ _ (hmem _ h0) (hmem _ h0)
            rwa [neg_one_smul, neg_add_cancel] at this
          | add g h _ _ ihg ihh =>
            have := lin 1 g h ihg ihh
            rwa [one_smul] at this
          | smul c g _ ihg =>
            have := lin (c - 1) g g ihg ihg
            rwa [sub_smul, one_smul, sub_add_cancel] at this
        have := key (Φ' j) (hsp j hjs (Finset.mem_insert_self j s')) x' (by rwa [Function.update_eq_self])
        rwa [Function.update_eq_self] at this
      · exact ih Φ' x' (fun i hi his => hw i hi fun h => by
            rcases Finset.mem_insert.1 h with h | h
            · exact hjs (h ▸ hi)
            · exact his h) (fun i hi his => hsp i hi (Finset.mem_insert_of_mem his)) hfam
  have hΨ : Ψ = prodHalf s a Φ := by
    funext t
    unfold prodHalf
    split_ifs with h
    · exact hΨ1 t h
    · exact hΨ0 t h
  rw [hfeq, hΨ]
  exact main s Φ x (fun i hi his => (his hi).elim) (fun i hi _ => (wsp i hi).2 (Φ i) (hΦ i hi))
    ⟨fun i hi => (hx i hi).2 (Tmi i) (hTmi i hi), hxo⟩
end GlobalTheory.PlaceTensor.SplitProduct
