-- Prove2me | solution 1 for GlobalTheory.TwistChar.exists_char
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T06:24:54.67402+00:00
-- url     : https://prove2.me/submissions/4a5f4bbc-d53b-46a1-9988-87438196862d

import Mathlib
import Definitions.hex_52.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_XiValIffXiAt
import Definitions.hex_b0.hex_4c.Def_Formalism_LocalToGlobal_ProjectiveLattices_DepthTie
import Definitions.hex_bd.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Jets_EmbShortThLeThetaPlain
import Definitions.hex_a3.hex_07.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsRootNear
import Definitions.hex_bf.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ContinuousCharacterFiniteOrderIntegralUnits
import Definitions.hex_fd.hex_98.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MemRangeOfOneTmulMem
import Definitions.hex_40.hex_01.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsTwistCharacterUnitsModSpecialIdeal
import Theorems.hex_bd.hex_53.Thm_GlobalTheory_TwistChar_exists_proj
import Theorems.hex_c5.hex_f1.Thm_GlobalTheory_TwistChar_exists_unit_lift
import Theorems.hex_5d.hex_69.Thm_GlobalTheory_TwistChar_exists_ratHat_add
import Theorems.hex_91.hex_c3.Thm_GlobalTheory_TwistChar_dvd_of_ratHat
import Theorems.hex_d9.hex_a0.Thm_GlobalTheory_TwistChar_exists_mem_map_ideal_of_adelicCompletion
import Theorems.hex_fd.hex_87.Thm_GlobalTheory_TwistChar_sg_mem_intHat
import Theorems.hex_ce.hex_19.Thm_GlobalTheory_TwistChar_sg_sg
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_40.hex_ae.Thm_GlobalTheory_AdLat_UnitRoot_sg_sg
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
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
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict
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
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj GlobalTheory.FinalJoin GlobalTheory.CompRat
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.TwistChar
open GlobalTheory.AdLat GlobalTheory.AdLat.RootNear
variable (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.TwistChar
theorem _root_.solution (c : E ≃ₐ[F] E) (hc : ∀ x, c (c x) = x) (bar : 𝓞 E →+* 𝓞 E)
    (hbar : ∀ a, ((bar a : 𝓞 E) : E) = c a) (M p : ℕ) (hp : 0 < p) (hMp : p.Coprime M) (I : Ideal (𝓞 E))
    (hI : I * I.map bar = Ideal.span {(p : 𝓞 E)}) (hII : I ⊔ I.map bar = ⊤)
    (L : IntermediateField ℚ ℂ) (xi : (RA F E)ˣ →* ℂˣ)
    (tame : ∀ x : (RA F E)ˣ, (x : RA F E) * sg _ c x = 1 →
      (∃ w ∈ intHat F E, (x : RA F E) - 1 = (M * p) • w) → xi x = 1)
    (ram : ∃ x : (RA F E)ˣ, (x : RA F E) * sg _ c x = 1 ∧ (∃ w ∈ intHat F E, (x : RA F E) - 1 = M • w) ∧ xi x ≠ 1)
    (val : ∀ x : (RA F E)ˣ, (x : RA F E) * sg _ c x = 1 → ((xi x : ℂˣ) : ℂ) ∈ L) :
    ∃ χ : (𝓞 E ⧸ I)ˣ →* Lˣ, χ ≠ 1 ∧ ∀ (x : (RA F E)ˣ) (a : 𝓞 E) (u : (𝓞 E ⧸ I)ˣ),
      (x : RA F E) * sg _ c x = 1 → (∃ w ∈ intHat F E, (x : RA F E) - 1 = M • w) →
      (u : 𝓞 E ⧸ I) = Ideal.Quotient.mk I a →
      (x : RA F E) - 1 ⊗ₜ (a : E) ∈ hat1 F ((algebraMap (𝓞 E) E) '' (I : Set (𝓞 E))) →
      ((xi x : ℂˣ) : ℂ) = (((χ u : Lˣ) : L) : ℂ) := by
  let cS : intHat F E →+* intHat F E :=
    (sg (FiniteAdeleRing (𝓞 F) F) c).toRingHom.restrict _ _ (sg_mem_intHat F E c)
  have hcS : ∀ z : intHat F E, (cS z : RA F E) = sg _ c z := fun _ => rfl
  obtain ⟨π, hπ, hsur, hker⟩ := exists_proj (ratHat F E) bar cS
    (fun a => IsFractionRing.injective (𝓞 E) E (by
      change ((bar (bar a) : 𝓞 E) : E) = a
      rw [hbar, hbar, hc]))
    (fun z => Subtype.ext (sg_sg F E c hc z))
    (fun a => Subtype.ext (by
      change (1 : FiniteAdeleRing (𝓞 F) F) ⊗ₜ[F] (c a) = (1 : FiniteAdeleRing (𝓞 F) F) ⊗ₜ[F] ((bar a : 𝓞 E) : E)
      rw [hbar]))
    M p hMp I hI hII (exists_unit_lift F E _) (exists_ratHat_add F E p hp) (dvd_of_ratHat F E p hp)
  let G : Subgroup (intHat F E)ˣ :=
    { carrier := {x | (x : intHat F E) * cS x = 1 ∧ ∃ w, (x : intHat F E) - 1 = M * w}
      one_mem' := ⟨by simp, 0, by simp⟩
      mul_mem' := by
        rintro x y ⟨hx, w, hw⟩ ⟨hy, w', hw'⟩
        refine ⟨?_, w * y + w', ?_⟩
        · rw [Units.val_mul, map_mul]
          linear_combination ((y : intHat F E) * cS y) * hx + hy
        · rw [Units.val_mul]
          linear_combination (y : intHat F E) * hw + hw'
      inv_mem' := by
        rintro x ⟨hx, w, hw⟩
        refine ⟨?_, -(w * (x⁻¹ : (intHat F E)ˣ)), ?_⟩
        · have h1 := x.mul_inv
          have h2 := congrArg cS h1
          rw [map_mul, map_one] at h2
          linear_combination (-((x⁻¹ : (intHat F E)ˣ) : intHat F E) * cS (x⁻¹ : (intHat F E)ˣ)) * hx +
            (cS x * cS (x⁻¹ : (intHat F E)ˣ)) * h1 + h2
        · linear_combination x.mul_inv - ((x⁻¹ : (intHat F E)ˣ) : intHat F E) * hw }
  let incG : G →* (RA F E)ˣ := (Units.map ((intHat F E).subtype : intHat F E →* RA F E)).comp G.subtype
  have hinc : ∀ x : G, (incG x : RA F E) = ((x : (intHat F E)ˣ) : intHat F E) := fun _ => rfl
  have hnorm : ∀ x : G, (incG x : RA F E) * sg _ c (incG x) = 1 := fun x => congrArg Subtype.val x.2.1
  let φ : G →* (𝓞 E ⧸ I)ˣ := (Units.map (π : intHat F E →* 𝓞 E ⧸ I)).comp G.subtype
  have hφ : Function.Surjective φ := fun u => by
    obtain ⟨x, h1, h2, h3⟩ := hsur u
    exact ⟨⟨x, h1, h2⟩, Units.ext h3⟩
  let ξ₀ : G →* L :=
    { toFun := fun x => ⟨_, val _ (hnorm x)⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun x y => Subtype.ext (by simp) }
  let ξ : G →* Lˣ := ξ₀.toHomUnits
  have hξ : ∀ x, (((ξ x : Lˣ) : L) : ℂ) = (xi (incG x) : ℂˣ) := fun _ => rfl
  have hle : φ.ker ≤ ξ.ker := by
    intro x hx
    obtain ⟨w, hw⟩ := hker _ x.2.1 x.2.2 (congrArg Units.val hx)
    have := tame _ (hnorm x) ⟨w, w.2, by
      have := congrArg Subtype.val hw
      rw [nsmul_eq_mul, hinc]
      push_cast at this ⊢
      exact this⟩
    refine Units.ext (Subtype.ext ?_)
    rw [hξ, this]
    rfl
  have hmk : ∀ x : (RA F E)ˣ, (x : RA F E) * sg _ c x = 1 → (∃ w ∈ intHat F E, (x : RA F E) - 1 = M • w) →
      ∃ g : G, incG g = x := by
    rintro x hx ⟨w, hw, h⟩
    have hxS : (x : RA F E) ∈ intHat F E := by
      rw [← sub_add_cancel (x : RA F E) 1, h]
      exact add_mem (nsmul_mem hw _) (one_mem _)
    have h1 : (⟨x, hxS⟩ : intHat F E) * cS ⟨x, hxS⟩ = 1 := Subtype.ext hx
    refine ⟨⟨⟨⟨x, hxS⟩, cS ⟨x, hxS⟩, h1, by rw [mul_comm]; exact h1⟩, h1, ⟨w, hw⟩, Subtype.ext ?_⟩, Units.ext rfl⟩
    rw [nsmul_eq_mul] at h
    push_cast
    exact h
  let χ : (𝓞 E ⧸ I)ˣ →* Lˣ := φ.liftOfSurjective hφ ⟨ξ, hle⟩
  have hχ : ∀ g, χ (φ g) = ξ g := fun g => MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ g
  refine ⟨χ, fun h => ?_, fun x a u hx hM hu ha => ?_⟩
  · obtain ⟨x, h1, h2, h3⟩ := ram
    obtain ⟨g, rfl⟩ := hmk x h1 h2
    apply h3
    apply Units.ext
    rw [← hξ, ← hχ, h]
    rfl
  · obtain ⟨g, rfl⟩ := hmk x hx hM
    obtain ⟨s, hs, hs'⟩ := exists_mem_map_ideal_of_adelicCompletion F E I _ ha
    have : φ g = u := by
      apply Units.ext
      rw [hu]
      refine hπ _ a ?_
      convert hs using 1
      exact Subtype.ext hs'.symm
    rw [← this, hχ, hξ]
end GlobalTheory.TwistChar
