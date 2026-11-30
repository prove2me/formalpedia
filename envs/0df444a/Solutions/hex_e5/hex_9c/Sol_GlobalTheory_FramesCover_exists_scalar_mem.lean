-- Prove2me | solution 1 for GlobalTheory.FramesCover.exists_scalar_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T01:25:07.963188+00:00
-- url     : https://prove2.me/submissions/adacba79-a727-416a-b52e-fc43ddf78747

import Mathlib
import Definitions.hex_da.hex_a3.Def_Formalism_LocalToGlobal_ProjectiveLattices_UnFree
import Definitions.hex_41.hex_25.Def_Formalism_LocalToGlobal_ProjectiveLattices_FibreUniformisationLevelTwo
import Definitions.hex_d0.hex_07.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FourierCoefficientDomain
import Definitions.hex_d8.hex_14.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpStatementPfH
import Definitions.hex_a0.hex_27.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PeriodCoordinatesQuadraticRelation
import Theorems.hex_16.hex_24.Thm_GlobalTheory_FramesCover_lead_eq_zero
import Theorems.hex_6a.hex_28.Thm_GlobalTheory_FramesCover_eq_smul_one
import Theorems.hex_32.hex_e8.Thm_GlobalTheory_FramesCover_coord_of_lattice
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_11.hex_35.Thm_Formalism_MainNotions_Closed_and
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
import Theorems.hex_39.hex_82.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_V_zero_app
import Theorems.hex_6c.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_orth_mem_dom
import Theorems.hex_c6.hex_cf.Thm_ReciprocityTheory_ChartRestriction_G_FD_FourierCoefficientDomain_isOpen_dom
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict
import Theorems.hex_83.hex_67.Thm_ReciprocityTheory_L2DbarEstimates_CkR_mul
import Theorems.hex_8a.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mul
import Theorems.hex_23.hex_0f.Thm_ReciprocityTheory_L2DbarEstimates_Holo_mul
import Theorems.hex_d7.hex_58.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_mul
import Theorems.hex_cd.hex_c7.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_mul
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
attribute [local simp] ReciprocityTheory.ChartRestriction.G.AR.Up.IW.V_zero_app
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
open NumberField Matrix ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory
open Set Filter Topology
namespace GlobalTheory
namespace FramesCover
theorem _root_.solution :
    ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ) (X : Data E r) (hr : 0 < r) (τ₁ : E →+* ℂ)
      (κ : Frame X.Ψ r → Fin r → ℂ), ContinuousOn κ X.dom →
      (∀ O : Set (Frame X.Ψ r), IsOpen O → O ⊆ X.dom → ∀ x ∈ O, ∀ ξ : Fin r → ℂ,
        ∀ᶠ t in nhdsWithin (0 : ℂ) {0}ᶜ, ∃ x' ∈ O, κ x' = κ x + t • ξ) →
      ∀ (S : Set (Matrix (Fin r) (Fin r) E)),
        (∀ x ∈ X.dom, ∃ W ∈ S, ∀ v ∈ X.Λ, ∀ w ∈ X.Λ,
          (κ x ⬝ᵥ Data.emb τ₁ (W *ᵥ v)) * (κ x ⬝ᵥ Data.emb τ₁ w) =
            (κ x ⬝ᵥ Data.emb τ₁ (W *ᵥ w)) * (κ x ⬝ᵥ Data.emb τ₁ v)) →
        ∃ W ∈ S, ∃ ζ : E, W = ζ • (1 : Matrix (Fin r) (Fin r) E) := by
  intro E _ _ _ r X hr τ₁ κ hκ hmove S hS
  haveI : Countable E := Countable.of_equiv _ (Module.finBasis ℚ E).equivFun.symm.toEquiv
  haveI : Countable (Matrix (Fin r) (Fin r) E) := inferInstanceAs (Countable (Fin r → Fin r → E))
  have hO : IsOpen X.dom := FourierCoefficientDomain.isOpen_dom X
  haveI : BaireSpace X.dom := hO.baireSpace
  haveI : Nonempty X.dom :=
    ⟨⟨_, ReciprocityTheory.ChartRestriction.G.AR.Up.IW.orth_mem_dom X _ (fun τ => (X.signature τ).choose_spec.2)⟩⟩
  have hκc : Continuous fun x : X.dom => κ x := hκ.restrict
  let C : S → Set X.dom := fun W => ⋂ v ∈ (X.Λ : Set (Fin r → E)), ⋂ w ∈ (X.Λ : Set (Fin r → E)),
    {x : X.dom | (κ x ⬝ᵥ Data.emb τ₁ ((W : Matrix (Fin r) (Fin r) E) *ᵥ v)) * (κ x ⬝ᵥ Data.emb τ₁ w) =
      (κ x ⬝ᵥ Data.emb τ₁ ((W : Matrix (Fin r) (Fin r) E) *ᵥ w)) * (κ x ⬝ᵥ Data.emb τ₁ v)}
  have hcl : ∀ W, IsClosed (C W) := fun W =>
    isClosed_biInter fun v _ => isClosed_biInter fun w _ =>
      isClosed_eq ((hκc.dotProduct continuous_const).mul (hκc.dotProduct continuous_const))
        ((hκc.dotProduct continuous_const).mul (hκc.dotProduct continuous_const))
  have hcov : ⋃ W, C W = univ := by
    refine eq_univ_of_forall fun x => ?_
    obtain ⟨W, hW, hx⟩ := hS x x.2
    refine mem_iUnion.mpr ⟨⟨W, hW⟩, ?_⟩
    simp only [C, mem_iInter, mem_setOf_eq]
    exact fun v hv w hw => hx v hv w hw
  obtain ⟨W, x, hx⟩ := nonempty_interior_of_iUnion_of_closed hcl hcov
  set O : Set (Frame X.Ψ r) := Subtype.val '' interior (C W) with hOdef
  have hOo : IsOpen O := hO.isOpenMap_subtype_val _ isOpen_interior
  have hOs : O ⊆ X.dom := by
    rintro _ ⟨y, _, rfl⟩
    exact y.2
  have hxO : (x : Frame X.Ψ r) ∈ O := ⟨x, hx, rfl⟩
  have key : ∀ y ∈ O, ∀ a b : Fin r, (∑ i, κ y i * τ₁ ((W : Matrix (Fin r) (Fin r) E) i a)) * κ y b =
      (∑ i, κ y i * τ₁ ((W : Matrix (Fin r) (Fin r) E) i b)) * κ y a := by
    rintro _ ⟨y, hy, rfl⟩ a b
    have hy' := interior_subset hy
    simp only [C, mem_iInter, mem_setOf_eq] at hy'
    exact FramesCover.coord_of_lattice X τ₁ W (κ y) hy' a b
  have hlin : ∀ (u ξ : Fin r → ℂ) (t : ℂ) (c : Fin r → ℂ),
      ∑ i, (u + t • ξ) i * c i = (∑ i, u i * c i) + t * ∑ i, ξ i * c i := by
    intro u ξ t c
    simp [add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
  have hall : ∀ (ξ : Fin r → ℂ) (a b : Fin r),
      (∑ i, ξ i * τ₁ ((W : Matrix (Fin r) (Fin r) E) i a)) * ξ b =
        (∑ i, ξ i * τ₁ ((W : Matrix (Fin r) (Fin r) E) i b)) * ξ a := by
    intro ξ a b
    have hev := (hmove O hOo hOs x hxO ξ).and self_mem_nhdsWithin
    obtain ⟨t₁, ⟨y₁, hy₁, e₁⟩, ht₁⟩ := hev.exists
    have ht₁' : t₁ ≠ 0 := ht₁
    obtain ⟨t₂, ⟨⟨y₂, hy₂, e₂⟩, ht₂⟩, ht₁₂⟩ :=
      (hev.and (nhdsWithin_le_nhds (eventually_ne_nhds ht₁'.symm))).exists
    have ht₂' : t₂ ≠ 0 := ht₂
    have k₀ := key x hxO a b
    have k₁ := key y₁ hy₁ a b
    have k₂ := key y₂ hy₂ a b
    rw [e₁, hlin, hlin] at k₁
    rw [e₂, hlin, hlin] at k₂
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at k₁ k₂
    exact FramesCover.lead_eq_zero ht₁' ht₂' (Ne.symm ht₁₂) k₀ k₁ k₂
  exact ⟨W, W.2, _, FramesCover.eq_smul_one hr τ₁ W hall⟩
end FramesCover
end GlobalTheory
