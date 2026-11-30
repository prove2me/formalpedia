-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SW.Fujisaki.core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T19:58:44.361137+00:00
-- url     : https://prove2.me/submissions/d465726b-5a03-47c6-9480-2c2850f2dce4

import Mathlib
import Definitions.hex_3a.hex_c5.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_HypJ
import Definitions.hex_14.hex_62.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdelesLocallyCompactSecondCountable
import Definitions.hex_0f.hex_29.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_TensorLocallyCompactRingStatement
import Definitions.hex_94.hex_ba.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_ExistsCompactForMeasurePreservingEndosStatement
import Definitions.hex_4b.hex_27.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_GroupActionHaarScalingContinuousStatement
import Definitions.hex_e0.hex_bd.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_RationalTuplesDiscreteCocompactAdelicStatement
import Definitions.hex_57.hex_34.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_HaarScalingUnderFlowStatement
import Definitions.hex_02.hex_e5.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdelicUnitsDecompositionFlowCompact
import Theorems.hex_f5.hex_b4.Thm_GlobalTheory_CompanionTheory_SW_Fujisaki_isCompact_units_setOf
import Theorems.hex_54.hex_57.Thm_GlobalTheory_CompanionTheory_SW_Fujisaki_continuous_act
import Theorems.hex_dc.hex_91.Thm_GlobalTheory_CompanionTheory_SW_Fujisaki_chi_flow
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_b0.hex_b7.Thm_GlobalTheory_AdelicU_restrictedEquiv_apply
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_5f.hex_2f.Thm_GlobalTheory_Doubling_flatSec_self
import Theorems.hex_c7.hex_f3.Thm_GlobalTheory_Doubling_unitFin_ideleAtInf
import Theorems.hex_b6.hex_ae.Thm_GlobalTheory_Doubling_unitFin_ideleAt_self
import Theorems.hex_34.hex_4b.Thm_GlobalTheory_Doubling_unitInf_ideleAt
import Theorems.hex_f3.hex_2d.Thm_GlobalTheory_Doubling_unitInf_ideleAtInf_self
import Theorems.hex_2e.hex_f6.Thm_GlobalTheory_Doubling_val_aOf
import Theorems.hex_a2.hex_23.Thm_GlobalTheory_Doubling_val_leviOf
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_ab.hex_aa.Thm_GlobalTheory_T_exists_compact_for_measure_preserving_endos
import Theorems.hex_7e.hex_ff.Thm_GlobalTheory_T_group_action_haar_scaling_continuous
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
attribute [local simp] GlobalTheory.AdelicU.heightGL_one
attribute [local simp] GlobalTheory.AdelicU.height_one
attribute [local simp] GlobalTheory.AdelicU.infEmb_tmul
attribute [local simp] GlobalTheory.AdelicU.restrictedEquiv_apply
attribute [local simp] GlobalTheory.CMVal.coe_latticeSub
attribute [local simp] GlobalTheory.Doubling.flatSec_self
attribute [local simp] GlobalTheory.Doubling.unitFin_ideleAtInf
attribute [local simp] GlobalTheory.Doubling.unitFin_ideleAt_self
attribute [local simp] GlobalTheory.Doubling.unitInf_ideleAt
attribute [local simp] GlobalTheory.Doubling.unitInf_ideleAtInf_self
attribute [local simp] GlobalTheory.Doubling.val_aOf
attribute [local simp] GlobalTheory.Doubling.val_leviOf
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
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
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix Pointwise
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.Fujisaki
variable {K : Type} [CommRing K] [TopologicalSpace K] [IsTopologicalRing K] [T2Space K]
namespace GlobalTheory.CompanionTheory.SW.Fujisaki
theorem _root_.solution {E : Type} [Field E] [Countable E] [LocallyCompactSpace K] [SecondCountableTopology K]
    (ι : E →+* K) [MeasurableSpace (Fin 1 → Fin 1 → K)] [BorelSpace (Fin 1 → Fin 1 → K)]
    (μ : Measure (Fin 1 → Fin 1 → K)) [μ.IsAddHaarMeasure] (hinf : μ Set.univ = ⊤)
    (hcov : ∃ C : Set (Fin 1 → Fin 1 → K), IsCompact C ∧
      ∀ y, ∃ X : Fin 1 → Fin 1 → E, y - (fun a i => ι (X a i)) ∈ C)
    (hfin : ∀ C : Set (Fin 1 → Fin 1 → K), IsCompact C →
      {X : Fin 1 → Fin 1 → E | (fun a i => ι (X a i)) ∈ C}.Finite)
    (τ : Multiplicative ℝ →* Kˣ) (hτ : Continuous τ) (D : ℝ) (hD : 0 < D)
    (hflow : ∀ x : ℝ, μ.map (fun X => ((τ (Multiplicative.ofAdd x) : Kˣ) : K) • X) =
      ENNReal.ofReal (Real.exp (-(D * x))) • μ) :
    ∃ ω : Set Kˣ, IsCompact ω ∧ ∀ a : Kˣ, ∃ (l : Eˣ) (a' c : Kˣ) (j : ℤ),
      (a' : K) = ι (l : E) ∧ c ∈ ω ∧ a = a' * τ (Multiplicative.ofAdd (j : ℝ)) * c := by
  obtain ⟨C, hCc, hC⟩ := hcov
  haveI : LocallyCompactSpace Kˣ := Units.isClosedEmbedding_embedProduct.locallyCompactSpace
  haveI : SecondCountableTopology Kᵐᵒᵖ :=
    (MulOpposite.opHomeomorph (M := K)).symm.secondCountableTopology
  haveI : SecondCountableTopology Kˣ := Units.isEmbedding_embedProduct.secondCountableTopology
  obtain ⟨χ, -, hχ⟩ := GlobalTheory.T.group_action_haar_scaling_continuous (Fin 1 → Fin 1 → K) μ Kˣ act continuous_act continuous_inv
    (fun y => by simp [act]) (fun s t y => by simp [act, mul_smul])
  let jj : (Fin 1 → Fin 1 → E) →+ (Fin 1 → Fin 1 → K) :=
    { toFun := fun X a i => ι (X a i)
      map_zero' := by ext a i; simp
      map_add' := fun X Y => by ext a i; simp }
  obtain ⟨ΩV, hΩc, hΩ⟩ := GlobalTheory.T.exists_compact_for_measure_preserving_endos (Fin 1 → Fin 1 → K) μ hinf (Fin 1 → Fin 1 → E) jj C hCc hC

  set Ω : Set K := (fun Y : Fin 1 → Fin 1 → K => Y 0 0) '' ΩV with hΩdef
  have hΩK : IsCompact Ω :=
    hΩc.image ((continuous_apply 0).comp (continuous_apply 0))
  have hΩ2 : IsCompact (Ω * Ω) := hΩK.mul hΩK
  have hconst : Continuous fun k : K => (fun _ _ => k : Fin 1 → Fin 1 → K) :=
    continuous_pi fun _ => continuous_pi fun _ => continuous_id
  have hS := hfin _ (hΩ2.image hconst)
  set Z : Set E := (fun X : Fin 1 → Fin 1 → E => X 0 0) '' {X : Fin 1 → Fin 1 → E |
    (fun a i => ι (X a i)) ∈ (fun k : K => (fun _ _ => k : Fin 1 → Fin 1 → K)) '' (Ω * Ω)} with hZdef
  have hZ : Z.Finite := hS.image _
  set Zi : Set K := (fun z : E => ι z⁻¹) '' Z with hZidef
  have hZi : IsCompact Zi := (hZ.image _).isCompact
  have hW : IsCompact (Zi * Ω) := hZi.mul hΩK
  have hω₀ := isCompact_units_setOf hΩK hW
  set T₀ : Set Kˣ := (fun r : ℝ => τ (Multiplicative.ofAdd r)) '' Set.Icc 0 1 with hT₀
  have hT₀c : IsCompact T₀ := isCompact_Icc.image
    (hτ.comp continuous_ofAdd)
  refine ⟨T₀ * {u : Kˣ | (u : K) ∈ Ω ∧ ((u⁻¹ : Kˣ) : K) ∈ Zi * Ω}, hT₀c.mul hω₀, fun a => ?_⟩

  have hτχ : ∀ x : ℝ, ((χ (τ (Multiplicative.ofAdd x)) : ℝ≥0) : ℝ) = Real.exp (-(D * x)) := by
    intro x
    refine chi_flow μ (Real.exp_pos _).le ?_
    rw [← hχ, ← hflow x]
    rfl
  have hχa : χ a ≠ 0 := by
    intro h
    have := map_mul χ a a⁻¹
    simp [h] at this
  set x : ℝ := -Real.log (χ a : ℝ) / D with hx
  set a₁ : Kˣ := a * τ (Multiplicative.ofAdd (-x)) with ha₁
  have hχ₁ : χ a₁ = 1 := by
    apply NNReal.coe_injective
    have hpos : 0 < (χ a : ℝ) := by exact_mod_cast pos_iff_ne_zero.2 hχa
    rw [ha₁, map_mul, NNReal.coe_mul, hτχ]
    have : -(D * -x) = -Real.log (χ a : ℝ) := by rw [hx]; field_simp
    rw [this, Real.exp_neg, Real.exp_log hpos]
    simp [hpos.ne']
  have hχ₂ : χ a₁⁻¹ = 1 := by rw [map_inv, hχ₁, inv_one]
  have hm₁ : μ.map (act a₁) = μ := by rw [hχ, hχ₁, one_smul]
  have hm₂ : μ.map (act a₁⁻¹) = μ := by rw [hχ, hχ₂, one_smul]
  have hcont : ∀ t : Kˣ, Continuous (act t) := fun t =>
    continuous_act.comp (continuous_const.prodMk continuous_id)
  obtain ⟨X, hX0, hX⟩ := hΩ (act a₁) (hcont _) hm₁
  obtain ⟨X', hX'0, hX'⟩ := hΩ (act a₁⁻¹) (hcont _) hm₂
  have hne : ∀ Y : Fin 1 → Fin 1 → E, Y ≠ 0 → Y 0 0 ≠ 0 := by
    intro Y hY h
    apply hY
    ext a i
    rw [Subsingleton.elim a 0, Subsingleton.elim i 0]
    simpa using h
  set l : E := X 0 0 with hl
  set l' : E := X' 0 0 with hl'
  have hl0 : l ≠ 0 := hne _ hX0
  have hl'0 : l' ≠ 0 := hne _ hX'0
  have h1 : (a₁ : K) * ι l ∈ Ω := ⟨_, hX, rfl⟩
  have h2 : ((a₁⁻¹ : Kˣ) : K) * ι l' ∈ Ω := ⟨_, hX', rfl⟩
  have hll : ι (l * l') ∈ Ω * Ω := by
    refine ⟨_, h1, _, h2, ?_⟩
    show (a₁ : K) * ι l * (((a₁⁻¹ : Kˣ) : K) * ι l') = ι (l * l')
    have hu : (a₁ : K) * ((a₁⁻¹ : Kˣ) : K) = 1 := Units.mul_inv_of_eq rfl
    calc (a₁ : K) * ι l * (((a₁⁻¹ : Kˣ) : K) * ι l')
        = ((a₁ : K) * ((a₁⁻¹ : Kˣ) : K)) * (ι l * ι l') := by ring
      _ = ι (l * l') := by rw [hu, one_mul, map_mul]
  have hz : l * l' ∈ Z := by
    refine ⟨fun _ _ => l * l', ⟨_, hll, rfl⟩, rfl⟩
  let lU : Eˣ := Units.mk0 l hl0
  let m : Kˣ := Units.map ι.toMonoidHom lU
  have hm : (m : K) = ι l := rfl
  have hmi : ((m⁻¹ : Kˣ) : K) = ι l⁻¹ := by
    show ι.toMonoidHom ((lU⁻¹ : Eˣ) : E) = _
    simp [lU]
  have hu1 : ((a₁ * m : Kˣ) : K) ∈ Ω := by simpa [hm] using h1
  have hu2 : (((a₁ * m)⁻¹ : Kˣ) : K) ∈ Zi * Ω := by
    refine ⟨ι (l * l')⁻¹, ⟨_, hz, rfl⟩, _, h2, ?_⟩
    show ι (l * l')⁻¹ * (((a₁⁻¹ : Kˣ) : K) * ι l') = _
    have e : ((a₁ * m)⁻¹ : Kˣ) = a₁⁻¹ * m⁻¹ := mul_inv _ _
    have ez : (l * l')⁻¹ = l'⁻¹ * l⁻¹ := mul_inv_rev _ _
    have : ι l'⁻¹ * ι l' = 1 := by rw [← map_mul, inv_mul_cancel₀ hl'0, map_one]
    rw [e, Units.val_mul, hmi, ez, map_mul]
    calc ι l'⁻¹ * ι l⁻¹ * (((a₁⁻¹ : Kˣ) : K) * ι l')
        = (ι l'⁻¹ * ι l') * (((a₁⁻¹ : Kˣ) : K) * ι l⁻¹) := by ring
      _ = _ := by rw [this, one_mul, mul_comm]
  have hfr : x - (⌊x⌋ : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.2 (Int.floor_le x), (sub_le_iff_le_add').2 (Int.lt_floor_add_one x).le |>.trans' le_rfl⟩
  refine ⟨lU⁻¹, m⁻¹, τ (Multiplicative.ofAdd (x - (⌊x⌋ : ℝ))) * (a₁ * m), ⌊x⌋, ?_, ?_, ?_⟩
  · exact hmi.trans (by simp [lU])
  · exact ⟨_, ⟨_, hfr, rfl⟩, _, ⟨hu1, hu2⟩, rfl⟩
  · have hone : τ (Multiplicative.ofAdd ((⌊x⌋ : ℤ) : ℝ)) * τ (Multiplicative.ofAdd (x - (⌊x⌋ : ℝ))) *
        τ (Multiplicative.ofAdd (-x)) = 1 := by
      rw [← map_mul, ← map_mul, ← ofAdd_add, ← ofAdd_add]
      simp
    calc a = (m⁻¹ * m) * (a * (τ (Multiplicative.ofAdd ((⌊x⌋ : ℤ) : ℝ)) *
          τ (Multiplicative.ofAdd (x - (⌊x⌋ : ℝ))) * τ (Multiplicative.ofAdd (-x)))) := by
            rw [hone]; simp
      _ = _ := by rw [ha₁]; ac_rfl
end GlobalTheory.CompanionTheory.SW.Fujisaki
