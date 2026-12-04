-- Prove2me | solution 1 for GlobalTheory.ToricRational.exists_inertia
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T05:30:04.190011+00:00
-- url     : https://prove2.me/submissions/be8a4491-3507-4c90-a679-c2a9044afe72

import Mathlib
import Definitions.hex_ea.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsHeckeLOfHasInf
import Definitions.hex_b4.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsValuationSubringIntegralClosureCompleteDVR
import Definitions.hex_05.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinPartEqOneOfLevel
import Definitions.hex_6a.hex_9c.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_LatticeNormTransport
import Definitions.hex_6f.hex_29.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ValApplySubLtOne
import Theorems.hex_ae.hex_20.Thm_GlobalTheory_ToricRational_mem_intBar
import Theorems.hex_d4.hex_60.Thm_GlobalTheory_ToricRational_val_lt_one
import Theorems.hex_a2.hex_3b.Thm_GlobalTheory_ToricRational_apply_mem_intBar
import Theorems.hex_2f.hex_fc.Thm_GlobalTheory_ToricRational_val_apply_sub_lt_one
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_74.hex_24.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineX
import Theorems.hex_0a.hex_35.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineY
import Theorems.hex_98.hex_04.Thm_GlobalTheory_WeierstrassCurve_affineMap_algebraMap
import Theorems.hex_24.hex_29.Thm_GlobalTheory_WeierstrassCurve_originMap_algebraMap
import Theorems.hex_91.hex_17.Thm_GlobalTheory_WeierstrassCurve_originMap_originW
import Theorems.hex_f1.hex_d7.Thm_GlobalTheory_WeierstrassCurve_originMap_originZ
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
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
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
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
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.CMVal.coe_latticeSub
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineX
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineY
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originW
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originZ
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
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


section
noncomputable section
open NumberField IsDedekindDomain ReciprocityTheory.Gal Formalism.ConjugateSelfDual GlobalTheory.CMVal GlobalTheory.HeckeGal IsLocalRing
namespace GlobalTheory.ToricRational
section Inertia
variable (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [IsAdicComplete (maximalIdeal O) O] [CharZero O]
variable {O}
private theorem valuation_lt_one_iff_mem_and_inv_not_mem {L : Type} [Field L] (B : ValuationSubring L) (z : L) :
    B.valuation z < 1 ↔ z ∈ B ∧ (z = 0 ∨ z⁻¹ ∉ B) := by
  constructor
  · intro h
    have hz : z ∈ B := (B.valuation_le_one_iff z).1 h.le
    refine ⟨hz, ?_⟩
    by_cases h0 : z = 0
    · exact Or.inl h0
    right
    intro hi
    have h3 := (B.valuation_le_one_iff _).2 hi
    rw [map_inv₀] at h3
    have hne : B.valuation z ≠ 0 := (Valuation.ne_zero_iff _).2 h0
    have h4 : 1 ≤ B.valuation z := by
      by_contra h5
      push_neg at h5
      have h6 := one_lt_inv₀ (zero_lt_iff.2 hne) |>.2 h5
      exact absurd h3 (not_le.2 h6)
    exact absurd h (not_lt.2 h4)
  · rintro ⟨hz, h0 | hi⟩
    · simp [h0]
    · have hv := (B.valuation_le_one_iff z).2 hz
      rcases lt_or_eq_of_le hv with h | h
      · exact h
      · exfalso
        apply hi
        rw [← B.valuation_le_one_iff, map_inv₀, h, inv_one]
private theorem comap_valuation_lt_one_iff' {K L : Type} [Field K] [Field L] (B : ValuationSubring L) (f : K →+* L)
    (z : K) : (B.comap f).valuation z < 1 ↔ B.valuation (f z) < 1 := by
  rw [valuation_lt_one_iff_mem_and_inv_not_mem, valuation_lt_one_iff_mem_and_inv_not_mem, ValuationSubring.mem_comap, ValuationSubring.mem_comap, map_inv₀,
    map_eq_zero]
end Inertia
section Fourier
end Fourier
section Values
variable {E : Type} [Field E] [NumberField E]
end Values
end GlobalTheory.ToricRational
end
end

set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ReciprocityTheory.Gal Formalism.ConjugateSelfDual GlobalTheory.CMVal GlobalTheory.HeckeGal IsLocalRing
open GlobalTheory GlobalTheory.ToricRational
variable (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [IsAdicComplete (maximalIdeal O) O] [CharZero O]
variable {O}
namespace GlobalTheory.ToricRational
theorem _root_.solution (hk : IsAlgClosed (ResidueField O)) {l : ℕ} (hl : l ≠ 0) (hO : (l : O) ∈ maximalIdeal O)
    {K Ω : Type} [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω]
    (J : Ω →+* AlgebraicClosure (FractionRing O))
    (hJ : ∀ x : K, J (algebraMap K Ω x) ∈ (algebraMap (FractionRing O) (AlgebraicClosure (FractionRing O))).range) :
    ∃ (v : HeightOneSpectrum (𝓞 K)) (A : ValuationSubring Ω), (l : 𝓞 K) ∈ v.asIdeal ∧ IsPlaceOver A v ∧
      ∀ τ : AlgebraicClosure (FractionRing O) ≃ₐ[FractionRing O] AlgebraicClosure (FractionRing O),
        ∃ g : G K Ω, g ∈ Ine (F := K) A ∧ ∀ x, J (g x) = τ (J x) := by
  classical
  haveI : IsAlgClosed Ω := IsAlgClosure.isAlgClosed K
  haveI : Algebra.IsAlgebraic K Ω := IsAlgClosure.isAlgebraic
  set A : ValuationSubring Ω := (intBar O).comap J with hA
  have hint : ∀ x : 𝓞 K, algebraMap K Ω (x : K) ∈ A := by
    intro x
    rw [ValuationSubring.mem_comap, mem_intBar]
    obtain ⟨p, hpm, hp⟩ := NumberField.RingOfIntegers.isIntegral_coe x
    refine ⟨p.map (Int.castRingHom O), hpm.map _, ?_⟩
    rw [Polynomial.eval₂_map, RingHom.ext_int ((algebraMap O (AlgebraicClosure (FractionRing O))).comp (Int.castRingHom O))
      ((J.comp (algebraMap K Ω)).comp (algebraMap ℤ K))]
    have h2 := Polynomial.hom_eval₂ p (algebraMap ℤ K) (J.comp (algebraMap K Ω)) (algebraMap (𝓞 K) K x)
    rw [hp, map_zero] at h2
    exact h2.symm
  set f : 𝓞 K →+* A := ((algebraMap K Ω).comp (algebraMap (𝓞 K) K)).codRestrict A hint with hf
  set P : Ideal (𝓞 K) := Ideal.comap f (IsLocalRing.maximalIdeal A) with hP
  have hPmem : ∀ x : 𝓞 K, x ∈ P ↔ A.valuation (algebraMap K Ω (x : K)) < 1 := by
    intro x
    rw [hP, Ideal.mem_comap]
    exact ValuationSubring.valuation_lt_one_iff A (f x)
  have hlP : (l : 𝓞 K) ∈ P := by
    rw [hPmem, hA, comap_valuation_lt_one_iff']
    have e : J (algebraMap K Ω ((l : 𝓞 K) : K)) = algebraMap O (AlgebraicClosure (FractionRing O)) (l : O) := by
      simp only [map_natCast]
    rw [e]
    exact val_lt_one hO
  have hl0 : (l : 𝓞 K) ≠ 0 := by
    intro h
    have h2 := congrArg (algebraMap (𝓞 K) K) h
    rw [map_natCast, map_zero, Nat.cast_eq_zero] at h2
    exact hl h2
  have hP0 : P ≠ ⊥ := by
    intro h
    rw [h] at hlP
    exact hl0 ((Submodule.mem_bot _).1 hlP)
  haveI : P.IsPrime := Ideal.comap_isPrime f _
  let v : HeightOneSpectrum (𝓞 K) := ⟨P, inferInstance, hP0⟩
  refine ⟨v, A, hlP, fun x => (hPmem x).symm, fun τ => ?_⟩
  have hfix : τ.toAlgHom.toRingHom.comp (J.comp (algebraMap K Ω)) = J.comp (algebraMap K Ω) := by
    ext c
    obtain ⟨w, hw⟩ := hJ c
    show τ (J (algebraMap K Ω c)) = J (algebraMap K Ω c)
    rw [← hw]
    exact τ.commutes w
  have hrange : ∀ x : Ω, ∃ y : Ω, J y = τ (J x) := by
    intro x
    set p := minpoly K x
    have hxi : IsIntegral K x := Algebra.IsIntegral.isIntegral x
    have hp0 : p ≠ 0 := minpoly.ne_zero hxi
    have key := Polynomial.hom_eval₂ p (J.comp (algebraMap K Ω)) τ.toAlgHom.toRingHom (J x)
    rw [hfix] at key
    have h0 : p.eval₂ (J.comp (algebraMap K Ω)) (J x) = 0 := by
      rw [← Polynomial.hom_eval₂, ← Polynomial.aeval_def, minpoly.aeval, map_zero]
    rw [h0, map_zero] at key
    have hroot : ((p.map (algebraMap K Ω)).map J).IsRoot (τ (J x)) := by
      rw [Polynomial.IsRoot, Polynomial.map_map, Polynomial.eval_map]
      exact key.symm
    have hspl : (p.map (algebraMap K Ω)).Splits :=
      Polynomial.splits_iff_card_roots.2 IsAlgClosed.card_roots_eq_natDegree
    obtain ⟨y, hy⟩ := hspl.mem_range_of_isRoot (Polynomial.map_ne_zero hp0) hroot
    exact ⟨y, hy⟩
  choose σ hσ using hrange
  let gh : Ω →ₐ[K] Ω :=
    { toFun := σ
      map_one' := J.injective (by simp only [hσ, map_one])
      map_mul' := fun a b => J.injective (by simp only [hσ, map_mul])
      map_zero' := J.injective (by simp only [hσ, map_zero])
      map_add' := fun a b => J.injective (by simp only [hσ, map_add])
      commutes' := fun c => J.injective (by
        rw [hσ]
        obtain ⟨w, hw⟩ := hJ c
        rw [← hw]
        exact τ.commutes w) }
  have hbij : Function.Bijective gh := Algebra.IsAlgebraic.algHom_bijective gh
  let g : G K Ω := AlgEquiv.ofBijective gh hbij
  have hg : ∀ x, J (g x) = τ (J x) := fun x => hσ x
  refine ⟨g, ?_, hg⟩
  show g ∈ Formalism.ConjugateSelfDual.Inertia (F := K) A
  refine And.intro ?_ (fun x hx => ?_)
  · open Pointwise in
    rw [ValuationSubring.decompositionSubgroup, MulAction.mem_stabilizer_iff]
    ext z
    have e : J (g (g⁻¹ • z)) = J z := by
      rw [AlgEquiv.smul_def, ← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]
    rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem, ValuationSubring.mem_comap,
      ValuationSubring.mem_comap, ← apply_mem_intBar τ, ← hg, e]
  · have hxA : x ∈ A := (A.valuation_le_one_iff x).1 hx
    rw [hA, comap_valuation_lt_one_iff', map_sub, hg]
    exact val_apply_sub_lt_one hk τ (ValuationSubring.mem_comap.1 hxA)
end GlobalTheory.ToricRational
