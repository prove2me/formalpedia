-- Prove2me | solution 1 for GlobalTheory.GaugeEx.ProdTransport.isProd_map_lrAct
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T19:02:48.189012+00:00
-- url     : https://prove2.me/submissions/d1fac046-78b6-4b97-89f9-1295209503cc

import Mathlib
import Definitions.hex_cb.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_T2SpaceNumberFieldInfiniteAdeles
import Definitions.hex_8d.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MeasurableEmbeddingAdelicTupleLocalComponentsStatement
import Definitions.hex_18.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IntegralPointsFinitePlaceTensorPropertiesStatement
import Definitions.hex_c1.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsRestrictedProductTupleMeasureMapLeftRightActio
import Theorems.hex_1f.hex_71.Thm_GlobalTheory_GaugeEx_ProdTransport_abstract_transport
import Theorems.hex_de.hex_7c.Thm_GlobalTheory_GaugeEx_ProdTransport_map_lrAct
import Theorems.hex_9d.hex_73.Thm_GlobalTheory_GaugeEx_ProdTransport_lrAct_mem
import Theorems.hex_48.hex_72.Thm_GlobalTheory_GaugeEx_ProdTransport_finiteOnCompacts_map
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_cc.hex_63.Thm_GlobalTheory_GaugeEx_mem_latV_iff
import Theorems.hex_94.hex_d2.Thm_GlobalTheory_T_integralPointsFinitePlaceTensor_properties
import Theorems.hex_fe.hex_a6.Thm_GlobalTheory_T_measurableEmbedding_adelicTuple_localComponents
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
open NumberField IsDedekindDomain MeasureTheory Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.GaugeEx
open scoped TensorProduct NNReal ENNReal
noncomputable section
open GlobalTheory GlobalTheory.GaugeEx GlobalTheory.GaugeEx.ProdTransport
namespace GlobalTheory.GaugeEx.ProdTransport
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E], ∀ (d : ℕ) (b : Module.Basis (Fin d) F E) (n M : ℕ) (ν : Measure (Fin n → Fin M → AF F ⊗[F] E)) (mi : Measure (Fin n → Fin M → Ainf F ⊗[F] E)) (mv : ∀ v : HeightOneSpectrum (𝓞 F), Measure (Fin n → Fin M → Fv F v ⊗[F] E)) (g : GL (Fin M) (AF F ⊗[F] E)) (γ : GL (Fin n) (AF F ⊗[F] E)), IsProd b ν mi mv → IsProd b (ν.map (lrAct g.val γ.val)) (mi.map (lrAct (g.val.map prInf) (γ.val.map prInf))) (fun v => (mv v).map (lrAct (g.val.map (prV v)) (γ.val.map (prV v)))) := by
  intro F E _ _ _ _ _ d b n M ν mi mv g γ ⟨⟨hmi, hmv, hsum⟩, H⟩
  classical
  obtain ⟨-, -, -, hcv⟩ := GlobalTheory.T.measurableEmbedding_adelicTuple_localComponents F E d b n M
  obtain ⟨hco, hsr, hz, -⟩ := GlobalTheory.T.integralPointsFinitePlaceTensor_properties F E (AlgHom.id F E) d b
  let eI := lrHomeo (Matrix.GeneralLinearGroup.map (prInf (F := F) (E := E)) g)
    (Matrix.GeneralLinearGroup.map (prInf (F := F) (E := E)) γ)
  let eV := fun v : HeightOneSpectrum (𝓞 F) =>
    lrHomeo (Matrix.GeneralLinearGroup.map (prV (F := F) (E := E) v) g)
      (Matrix.GeneralLinearGroup.map (prV (F := F) (E := E) v) γ)
  have hlat : ∀ v : HeightOneSpectrum (𝓞 F), (latV b v : Set (Fin n → Fin M → Fv F v ⊗[F] E)) =
      Set.univ.pi fun _ => Set.univ.pi fun _ => intV b v := fun v => by
    ext Y; simp only [mem_latV_iff, Set.mem_univ_pi]
  have hlc : ∀ v : HeightOneSpectrum (𝓞 F),
      IsCompact (latV b v : Set (Fin n → Fin M → Fv F v ⊗[F] E)) := fun v => by
    rw [hlat]
    exact isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => (hco v).1
  have hL : ∀ v : HeightOneSpectrum (𝓞 F),
      MeasurableSet (latV b v : Set (Fin n → Fin M → Fv F v ⊗[F] E)) := fun v =>
    (hlc v).isClosed.measurableSet
  have hmat : ∀ {k : ℕ} (A : Matrix (Fin k) (Fin k) (AF F ⊗[F] E)),
      ∀ᶠ v : HeightOneSpectrum (𝓞 F) in Filter.cofinite, ∀ i j, prV v (A i j) ∈ intV b v := fun A =>
    Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j => hz _
  have hev : ∀ᶠ v : HeightOneSpectrum (𝓞 F) in Filter.cofinite, eV v ⁻¹' latV b v = latV b v := by
    filter_upwards [hsr, hmat g.val, hmat γ.val, hmat g⁻¹.val, hmat γ⁻¹.val] with v h0 h1 h2 h3 h4
    ext Y
    constructor
    · intro hY
      have := lrAct_mem (intVAdd b v) h0.2.1 (g⁻¹.val.map (prV v)) (γ⁻¹.val.map (prV v)) h3 h4 _ hY
      have e : lrAct (g⁻¹.val.map (prV v)) (γ⁻¹.val.map (prV v)) (eV v Y) = Y := by
        refine lrAct_lrAct (g.val.map (prV v)) _ (γ.val.map (prV v)) _ ?_ ?_ Y
        · rw [← Matrix.map_mul, g.inv_mul, Matrix.map_one _ (map_zero _) (map_one _)]
        · rw [← Matrix.map_mul, γ.mul_inv, Matrix.map_one _ (map_zero _) (map_one _)]
      rw [e] at this
      exact this
    · intro hY
      exact lrAct_mem (intVAdd b v) h0.2.1 (g.val.map (prV v)) (γ.val.map (prV v)) h1 h2 _ hY
  have hfinS := Filter.eventually_cofinite.1 hev
  have hS₀ : ∀ v ∉ hfinS.toFinset, eV v ⁻¹' latV b v = latV b v := fun v hv => by
    simpa using hv
  have hsum' : Summable fun v => |((mv v).map (eV v) (latV b v)).toReal - 1| := by
    refine (summable_congr_cofinite ?_).1 hsum
    filter_upwards [hev] with v hv
    rw [Measure.map_apply (eV v).continuous.measurable (hL v), hv]
  refine ⟨⟨finiteOnCompacts_map eI mi hmi, fun v => finiteOnCompacts_map (eV v) (mv v) (hmv v), hsum'⟩,
    fun S fi fv hfi hfv => ?_⟩
  exact abstract_transport projInf (fun v X => projV v (projFin X)) (fun v => (hcv v).measurable)
    (fun v => latV b v) hL (lrHomeo g γ).toMeasurableEquiv eI (fun v => eV v) eI.continuous.measurable
    (fun v => (eV v).continuous.measurable) (fun X => map_lrAct prInf g.val γ.val X)
    (fun v X => map_lrAct (prV v) g.val γ.val X) hfinS.toFinset hS₀ ν mi mv
    (fun v => by
      have := hmv v
      exact ((eV v).isCompact_preimage.2 (hlc v)).measure_lt_top.ne) hsum' H S fi fv hfi hfv
end GlobalTheory.GaugeEx.ProdTransport
