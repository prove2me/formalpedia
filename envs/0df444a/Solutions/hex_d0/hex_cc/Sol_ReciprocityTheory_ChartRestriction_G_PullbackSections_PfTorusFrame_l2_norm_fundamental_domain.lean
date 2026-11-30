-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.PullbackSections.PfTorusFrame.l2_norm_fundamental_domain
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T14:26:02.734542+00:00
-- url     : https://prove2.me/submissions/96459efe-80ea-4fcb-82f9-4b9869b96699

import Definitions.hex_bf.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_SupGenTies
import Definitions.hex_c3.hex_d7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_SupSec
import Definitions.hex_d9.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_SumSingleEmbeddingExtendLe
import Definitions.hex_19.hex_9a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_LemmaS
import Definitions.hex_1f.hex_71.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_HfRsmulRight
import Definitions.hex_a2.hex_d3.Def_Formalism_LocalToGlobal_ProjectiveLattices_DatTheta
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_e2.hex_8b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_TorusFrame
import Theorems.hex_b7.hex_b1.Thm_Formalism_FrobeniusOrbits_Decomp_restrict_smul
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_e8.hex_d1.Thm_ReciprocityTheory_ChartRestriction_G_I2_lemS_periodic
import Theorems.hex_30.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_PfSupSec_sec_mem
import Theorems.hex_c8.hex_36.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_PfSupSec_symmetricMeasure_l2Norm_eq_resolutionL2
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
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.PullbackSections ReciprocityTheory.ChartRestriction.G.PullbackSections.PfTorusFrame
open NumberField MeasureTheory ReciprocityTheory.ChartRestriction.G.I2 ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace ReciprocityTheory.ChartRestriction.G.PullbackSections.PfTorusFrame
theorem _root_.solution (T : PT E) (s : (Fin 1 → Vsp T.dim) → ℂ) (hs : s ∈ T.Sec 1 1) {g : ℕ}
    (L : (Fin g → ℂ) ≃ₗ[ℝ] Vsp T.dim) (Λg : AddSubgroup (Fin g → ℂ)) (hΛ : ∀ γ, γ ∈ T.L ↔ L.symm γ ∈ Λg)
    (Fd : Set (Fin g → ℂ)) (hFd : IsAddFundamentalDomain Λg Fd volume) (θ : (Fin g → ℂ) → ℂ)
    (hθ : ∀ z, ‖s (fun _ => L z)‖ = ‖θ z‖) (Hm : Matrix (Fin g) (Fin g) ℂ)
    (hH : ∀ z, (hermForm Hm z z).re = ‖L z‖ ^ 2)
    (hc9 : (∫ z in Fd, ‖θ z‖ ^ 2 * Real.exp (-Real.pi * (hermForm Hm z z).re)) / (volume Fd).toReal = 1) :
    T.l2 1 s = 1 := by
  set F : Vsp T.dim → ℂ := fun v => s (fun _ => v) with hFdef
  set G : Vsp T.dim → ℝ := (PfSupSec.toGT T).ptN2 1 F with hGdef
  have hint : ∀ z, ‖θ z‖ ^ 2 * Real.exp (-Real.pi * (hermForm Hm z z).re) = G (L z) := by
    intro z
    rw [← hθ z, hH, hGdef]
    simp [GT.ptN2, hFdef]
  simp only [hint] at hc9

  let e : (Fin g → ℂ) ≃L[ℝ] Vsp T.dim := L.toContinuousLinearEquiv
  let em : (Fin g → ℂ) ≃ᵐ Vsp T.dim := e.toHomeomorph.toMeasurableEquiv
  have hem : ∀ z, em z = L z := fun z => rfl
  set μ : Measure (Vsp T.dim) := Measure.map em volume with hμdef
  have : μ.IsAddHaarMeasure := e.isAddHaarMeasure_map volume
  have hμ : μ = Measure.addHaarScalarFactor μ volume • volume :=
    Measure.isAddLeftInvariant_eq_smul_of_regular μ volume
  set c := Measure.addHaarScalarFactor μ volume with hcdef
  have hc : 0 < c := Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure μ volume
  set Fd' : Set (Vsp T.dim) := em.symm ⁻¹' Fd with hFd'def
  have hpre : em ⁻¹' Fd' = Fd := by rw [hFd'def]; exact em.preimage_symm_preimage Fd
  have I1 : ∫ z in Fd, G (L z) = (c : ℝ) * ∫ v in Fd', G v := by
    have h1 := setIntegral_map_equiv em G Fd' (μ := volume)
    rw [hpre] at h1
    simp only [hem] at h1
    rw [← h1, ← hμdef, hμ, Measure.restrict_smul, integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul]
  have V1 : (volume Fd).toReal = (c : ℝ) * (volume Fd').toReal := by
    have h1 : μ Fd' = volume Fd := by rw [hμdef, MeasurableEquiv.map_apply, hpre]
    rw [← h1, hμ, Measure.smul_apply, ENNReal.toReal_smul, NNReal.smul_def, smul_eq_mul]

  let eq : ↥(lat T.b) ≃ ↥Λg :=
    { toFun := fun γ => ⟨L.symm γ, (hΛ γ).1 γ.2⟩
      invFun := fun p => ⟨L p, (hΛ (L p)).2 (by simpa using p.2)⟩
      left_inv := fun γ => by ext1; simp
      right_inv := fun p => by ext1; simp }
  have hqmp : Measure.QuasiMeasurePreserving em.symm volume volume := by
    refine ⟨em.symm.measurable, ?_⟩
    have : (Measure.map em.symm (volume : Measure (Vsp T.dim))).IsAddHaarMeasure :=
      e.symm.isAddHaarMeasure_map volume
    rw [Measure.isAddLeftInvariant_eq_smul_of_regular (Measure.map em.symm (volume : Measure (Vsp T.dim))) volume]
    exact Measure.smul_absolutelyContinuous
  have hFd2 : IsAddFundamentalDomain ↥(lat T.b) (em.toEquiv '' Fd) volume :=
    hFd.image_of_equiv em.toEquiv hqmp eq (fun γ z => by
      show L (L.symm γ + z) = (γ : Vsp T.dim) + L z
      rw [map_add, LinearEquiv.apply_symm_apply])
  have himg : em.toEquiv '' Fd = Fd' := by
    ext v
    constructor
    · rintro ⟨z, hz, rfl⟩
      show em.symm (em z) ∈ Fd
      simpa using hz
    · intro hv
      exact ⟨em.symm v, hv, by simp⟩
  rw [himg] at hFd2
  haveI : VAddInvariantMeasure ↥(lat T.b) (Vsp T.dim) volume :=
    ⟨fun γ s _ => measure_preimage_add volume (γ : Vsp T.dim) s⟩
  have hstd : IsAddFundamentalDomain ↥(lat T.b) (ZSpan.fundamentalDomain T.b) volume :=
    ZSpan.isAddFundamentalDomain T.b volume
  have hper : ∀ (γ : ↥(lat T.b)) (v : Vsp T.dim), G (γ +ᵥ v) = G v := fun γ v =>
    ReciprocityTheory.ChartRestriction.G.I2.lemS_periodic (PfSupSec.toGT T) 1 (PfSupSec.sec_mem T hs) γ.2 v
  have hI : ∫ v in Fd', G v = ∫ v in ZSpan.fundamentalDomain T.b, G v := hFd2.setIntegral_eq hstd hper
  have hV : volume Fd' = volume (ZSpan.fundamentalDomain T.b) := hFd2.measure_eq hstd
  rw [PfSupSec.symmetricMeasure_l2Norm_eq_resolutionL2]
  show ⨍ v in ZSpan.fundamentalDomain T.b, G v = 1
  rw [setAverage_eq, measureReal_def, ← hV, ← hI]
  rw [I1, V1] at hc9
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc
  by_cases h0 : (volume Fd').toReal = 0
  · rw [h0, mul_zero, div_zero] at hc9; exact absurd hc9 zero_ne_one
  rw [mul_div_mul_left _ _ hc'.ne'] at hc9
  rw [smul_eq_mul, ← hc9]
  field_simp
end ReciprocityTheory.ChartRestriction.G.PullbackSections.PfTorusFrame
