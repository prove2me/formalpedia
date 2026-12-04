-- Prove2me | solution 1 for Formalism.MainNotions.TestSideCounting.rhoAtG_of_pair
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T19:58:18.460387+00:00
-- url     : https://prove2.me/submissions/c6108afe-5430-475d-8153-d44ebe01ff2c

import Definitions.hex_88.hex_d4.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_RestCloudBOfTop
import Definitions.hex_78.hex_e7.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_TestSideEdge
import Definitions.hex_1d.hex_f0.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_RhoAtGOfPair
import Theorems.hex_73.hex_3c.Thm_Formalism_MainNotions_TestSideCounting_HL_refl
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_61.hex_57.Thm_Formalism_G0_AllButLESmithP_key
import Theorems.hex_89.hex_2b.Thm_Formalism_G0_TopsConditionalProbabilityWindows_key
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_07.hex_a4.Thm_Formalism_InvariantFactorPaths_BranchingDimensions_TTyp_key
import Theorems.hex_83.hex_54.Thm_Formalism_L2_G_Model_bePerfect
import Theorems.hex_44.hex_8f.Thm_Formalism_L2_G_Model_dualInclusionLattices
import Theorems.hex_d9.hex_db.Thm_Formalism_L2_G_Model_dual_edge
import Theorems.hex_a6.hex_38.Thm_Formalism_L2_G_Model_hlSpans
import Theorems.hex_30.hex_ea.Thm_Formalism_L2_G_Model_p_eq
import Theorems.hex_0d.hex_86.Thm_Formalism_L2_G_Model_products_sections_integral
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_bb.hex_d6.Thm_Formalism_MainNotions_Pf14_Ar_add
import Theorems.hex_35.hex_27.Thm_Formalism_MainNotions_Pf14_HL_mul
import Theorems.hex_7c.hex_7e.Thm_Formalism_MainNotions_Pf14_Re_le_scale_HL
import Theorems.hex_6d.hex_1f.Thm_Formalism_MainNotions_Pf14_be_add_right
import Theorems.hex_6c.hex_4c.Thm_Formalism_MainNotions_Pf14_be_smulK_left
import Theorems.hex_ec.hex_7c.Thm_Formalism_MainNotions_Pf14_be_smulK_right
import Theorems.hex_3c.hex_51.Thm_Formalism_MainNotions_Pf14_edge_lattice_mul_of_weight_sum
import Theorems.hex_b6.hex_58.Thm_Formalism_MainNotions_Pf14_flW_dom
import Theorems.hex_96.hex_1a.Thm_Formalism_MainNotions_Pf14_isDominant_add
import Theorems.hex_de.hex_c5.Thm_Formalism_MainNotions_Pf14_mem_scale
import Theorems.hex_41.hex_a0.Thm_Formalism_MainNotions_Pf14_mulV_coe
import Theorems.hex_b5.hex_6f.Thm_Formalism_MainNotions_Pf14_w_ne_zero
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
import Theorems.hex_87.hex_ea.Thm_Reformulated_AutPerF_PFlat_coe_smul
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_e3.hex_90.Thm_Reformulated_AutPerF_tateModule_coe_smul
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
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.Pf14.mulV_coe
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
open Formalism Formalism.MainNotions Formalism.MainNotions.TestSideCounting
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 MvPolynomial
set_option maxHeartbeats 1600000
namespace Formalism.MainNotions.TestSideCounting
theorem _root_.solution (D : Formalism.BasicNotions.D7) {p n' : ℕ} {W Qq O Kf : Type} [CommRing W] [IsDomain W]
    [IsDiscreteValuationRing W] [Field Qq] [Algebra W Qq] [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf]
    [Algebra O Kf] {ι : Qq →+* Kf} {σ : Qq ≃+* Qq} {j : W →+* O} {w : O} (h : HidaSetting p n' W Qq O Kf ι σ j w) {m : ℕ}
    (r : ℕ) (TT : Finset (Fin n')) (d : Fin n' → ℕ) (rest lam : Fin n' → Fin (m + 1) → ℤ) (hlam : lam = flW d + rest)
    (hdr : IsDominant rest) (c0 loss : ℕ) (hord : ordMax r rest ≤ loss) (bK : ℝ) (e : Edge W Qq (m + 1))
    (he : IsEdge p n' r e) (Θ : ↥((Pol (KK O) (ι := Fin n') (m + 1) d).restrictScalars O) ≃ₗ[O] ↥(Vsp Kf (flW (m := m) d)))
    (hP : PairAt p n' ι σ w r TT d rest lam c0 bK e Θ) :
    ∃ κ : ℕ, (κ : ℝ) ≤ bK ∧ RhoAtG p n' ι σ w r TT d rest lam c0 loss κ e Θ := by
  classical
  obtain ⟨κ0, κf, Ψ0, Ψf, hκ, a1, a2, a3, b1, b2, b3, hon, hop⟩ := hP
  have hw := w_ne_zero h
  have hp0 : (p : Kf) ≠ 0 := by rw [Formalism.L2.G.Model.p_eq h]; exact pow_ne_zero _ hw
  have hfd : IsDominant (flW (m := m) d) := flW_dom _
  have hdl : IsDominant lam := by rw [hlam]; exact isDominant_add hfd hdr
  have hAr : Ar r lam = Ar r (flW (m := m) d) + Ar r rest := by rw [hlam]; exact Ar_add r _ _
  have hM := Formalism.L2.G.Model.products_sections_integral D
  set cw : Kf := algebraMap O Kf w with hcw
  have bpl := fun e' (he' : IsEdge p n' r e') => Formalism.L2.G.Model.bePerfect p n' W Qq O Kf ι σ j w h m r lam hdl e' he'
  have bpf := fun e' (he' : IsEdge p n' r e') =>
    Formalism.L2.G.Model.bePerfect p n' W Qq O Kf ι σ j w h m r (flW (m := m) d) hfd e' he'
  obtain ⟨xb, -⟩ := Formalism.L2.G.Model.hlSpans p n' W Qq O Kf ι σ j w h m (flW (m := m) d) hfd e.tgt he.2.1
  have : Module.Finite Kf (Vsp Kf (flW (m := m) d)) := Module.Finite.of_basis xb
  let mulR : Vsp Kf rest → (Vsp Kf (flW (m := m) d) →ₗ[Kf] Vsp Kf lam) := fun β =>
    (LinearMap.mulRight Kf (β : MvPolynomial (Fin n' × (Fin (m + 1) × Fin (m + 1))) Kf)).restrict (fun x hx => V_mul Kf hlam hfd hdr hx β.2)
  have hmulR : ∀ β y, ((mulR β y : Vsp Kf lam) : MvPolynomial (Fin n' × (Fin (m + 1) × Fin (m + 1))) Kf) = (y : MvPolynomial (Fin n' × (Fin (m + 1) × Fin (m + 1))) Kf) * (β : MvPolynomial (Fin n' × (Fin (m + 1) × Fin (m + 1))) Kf) := fun β y => rfl
  let Λ : Vsp Kf rest → (Module.Dual Kf (Vsp Kf (flW (m := m) d)) →ₗ[Kf] Module.Dual Kf (Vsp Kf lam)) := fun β =>
    ((p : Kf) ^ κ0) • (Ψ0.symm.toLinearMap ∘ₗ mulR β ∘ₗ Ψf.toLinearMap)
  have hΛ : ∀ β T, Λ β T = Ψ0.symm ((p : Kf) ^ κ0 • mulR β (Ψf T)) := by
    intro β T
    simp only [Λ, LinearMap.smul_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, map_smul]
  have hΛs : ∀ (c : Kf) β T, Λ (c • β) T = c • Λ β T := by
    intro c β T
    have e : mulR (c • β) (Ψf T) = c • mulR β (Ψf T) := Subtype.ext (by
      rw [hmulR, Submodule.coe_smul, Submodule.coe_smul, hmulR, mul_smul_comm])
    rw [hΛ, hΛ, e, smul_comm ((p : Kf) ^ κ0) c, map_smul]
  let ρ : Vsp Kf rest → (Vsp Kf lam →ₗ[Kf] Vsp Kf (flW (m := m) d)) := fun β =>
    (Module.evalEquiv Kf (Vsp Kf (flW (m := m) d))).symm.toLinearMap ∘ₗ
      (((p : Kf) ^ Ar r rest) • Λ β).dualMap ∘ₗ Module.Dual.eval Kf (Vsp Kf lam)
  have hρ : ∀ β T u, T (ρ β u) = (p : Kf) ^ Ar r rest * Λ β T u := by
    intro β T u
    simp only [ρ, LinearMap.comp_apply, LinearEquiv.coe_coe, Module.apply_evalEquiv_symm_apply,
      LinearMap.dualMap_apply, Module.Dual.eval_apply, LinearMap.smul_apply, smul_eq_mul]
  have hI : ∀ β u T, be p r (flW d) (ρ β u) T = be p r lam u (Λ β T) := by
    intro β u T
    unfold be
    rw [map_smul, map_smul, hρ, smul_eq_mul, smul_eq_mul, hAr, zpow_add₀ hp0, mul_assoc]

  have hmem : ∀ e' : Edge W Qq (m + 1), IsEdge p n' r e' → e'.tgt = e.tgt → ∀ β ∈ Re p ι σ w r rest e'.dual,
      ∀ T ∈ Re' p ι σ w r (flW d) e', Λ β T ∈ Re' p ι σ w r lam e' := by
    intro e' he' htg β hβ T hT
    rw [hΛ]
    exact b2 e' he' htg _ (edge_lattice_mul_of_weight_sum D hM p ι σ w hw r hlam hfd hdr e'.dual (hmulR β _) (a2 e' he' htg T hT) hβ)
  have hed := fun e' (he' : IsEdge p n' r e') => (Formalism.L2.G.Model.dual_edge h m r e' he').1

  have hβH : ∀ β ∈ Re p ι σ w r rest e.dual, ∃ β' ∈ HL (O := O) ι σ rest (latDual e.tgt), cw ^ (-(loss : ℤ)) • β' = β :=
    fun β hβ => mem_scale.1 (Re_le_scale_HL h m r rest hdr e.dual (hed e he) loss hord hβ)
  refine ⟨κ0 + κf, hκ, {β : Vsp Kf rest // β ∈ Re p ι σ w r rest e.dual}, fun β => ρ β.1, ?_, ?_, ?_, ?_, ?_⟩
  · intro β u hu
    rw [(bpf e he).2]
    intro T hT
    rw [hI]
    exact ((bpl e he).1 _).1 (hmem e he rfl β.1 β.2 T hT) u hu
  · intro β e' he' htg u hu
    obtain ⟨β', hβ', hβe⟩ := hβH β.1 β.2
    have hβ'' : β' ∈ Re p ι σ w r rest e'.dual :=
      (Formalism.L2.G.Model.dualInclusionLattices p n' W Qq O Kf ι σ j w h m r rest hdr e'.dual (hed e' he')).1 (by
        show β' ∈ HL (O := O) ι σ rest (latDual e'.tgt)
        rw [htg]; exact hβ')
    refine mem_scale.2 ⟨cw ^ (loss : ℤ) • ρ β.1 u, ?_, by
      rw [smul_smul, ← zpow_add₀ hw]; simp⟩
    rw [(bpf e' he').2]
    intro T hT
    rw [be_smulK_left, hI, ← hβe, hΛs, be_smulK_right, ← mul_assoc, ← zpow_add₀ hw]
    simp only [add_neg_cancel, zpow_zero, one_mul]
    exact ((bpl e' he').1 _).1 (hmem e' he' htg β' hβ'' T hT) u hu
  · intro β u hu
    obtain ⟨β', hβ', hβe⟩ := hβH β.1 β.2
    refine mem_scale.2 ⟨((p : Kf) ^ Ar r rest * cw ^ (-(loss : ℤ)))⁻¹ • ρ β.1 u, ?_, by
      rw [smul_smul, mul_inv_cancel₀ (mul_ne_zero (zpow_ne_zero _ hp0) (zpow_ne_zero _ hw)), one_smul]⟩
    apply HL_refl h _ hfd e.tgt he.2.1
    intro T hT
    rw [map_smul, hρ, ← hβe, hΛs, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul]
    have e1 : ((p : Kf) ^ Ar r rest * cw ^ (-(loss : ℤ)))⁻¹ * ((p : Kf) ^ Ar r rest * (cw ^ (-(loss : ℤ)) * Λ β' T u)) =
        Λ β' T u := by
      have h1 := zpow_ne_zero (Ar r rest) hp0
      have h2 := zpow_ne_zero (-(loss : ℤ)) hw
      field_simp
    rw [e1, hΛ]
    have h3 : mulR β' (Ψf T) ∈ HL (O := O) ι σ lam (latDual e.tgt) := by
      have := HL_mul D hM ι σ hlam hfd hdr (latDual e.tgt) cw hw 0 0 (hmulR β' (Ψf T))
        (mem_scale.2 ⟨_, a1 T hT, by simp⟩) (mem_scale.2 ⟨_, hβ', by simp⟩)
      obtain ⟨z, hz, hze⟩ := mem_scale.1 this
      rw [← hze]
      simpa using hz
    exact b1 _ h3 u hu
  · intro β F s u hu
    obtain ⟨F', hF', hT⟩ := hop β.1 F s u hu
    refine ⟨F', hF', ?_⟩
    rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff Kf]
    intro T
    rw [map_sub, sub_eq_zero, hρ, hΛ, map_smul, LinearMap.smul_apply, smul_eq_mul]
    exact hT T _ (hmulR β.1 (Ψf T))
  · intro u hu hall
    refine mem_scale.2 ⟨cw ^ (-(1 : ℤ)) • u, ?_, by rw [smul_smul, ← zpow_add₀ hw]; simp⟩
    rw [(bpl e he).2]
    intro G hG
    have key : ∀ z ∈ Submodule.span O {z : Vsp Kf lam | ∃ y ∈ Re p ι σ w r (flW d) e.dual,
        ∃ β ∈ Re p ι σ w r rest e.dual, (z : MvPolynomial (Fin n' × (Fin (m + 1) × Fin (m + 1))) Kf) = (y : MvPolynomial (Fin n' × (Fin (m + 1) × Fin (m + 1))) Kf) * (β : MvPolynomial (Fin n' × (Fin (m + 1) × Fin (m + 1))) Kf)},
        be p r lam (cw ^ (-(1 : ℤ)) • u) (Ψ0.symm z) ∈ Set.range (algebraMap O Kf) := by
      intro z hz
      induction hz using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨y, hy, β, hβ, hzy⟩ := hz
        have hT := a3 y hy
        obtain ⟨z', hz', hz'e⟩ := mem_scale.1 (hall ⟨β, hβ⟩)
        obtain ⟨a, ha⟩ := ((bpf e he).1 _).1 hT z' hz'
        have e1 : Λ β (Ψf.symm ((p : Kf) ^ κf • y)) = ((p : Kf) ^ κ0 * (p : Kf) ^ κf) • Ψ0.symm z := by
          rw [hΛ, Ψf.apply_symm_apply, map_smul, map_smul, map_smul, smul_smul]
          congr 2
          apply Subtype.ext
          rw [hmulR, hzy]
        have e2 := hI β u (Ψf.symm ((p : Kf) ^ κf • y))
        rw [e1, be_smulK_right] at e2
        have e2' : be p r (flW d) (ρ β u) (Ψf.symm ((p : Kf) ^ κf • y)) =
            cw ^ ((2 * (κ0 + κf) + 1 : ℕ) : ℤ) * algebraMap O Kf a := by
          rw [← hz'e, be_smulK_left, ha]
        rw [e2'] at e2
        refine ⟨a, ?_⟩
        rw [be_smulK_left]
        have e3 : (p : Kf) ^ κ0 * (p : Kf) ^ κf = cw ^ ((2 * (κ0 + κf) : ℕ) : ℤ) := by
          rw [← pow_add, Formalism.L2.G.Model.p_eq h, ← pow_mul, zpow_natCast]
        rw [e3] at e2
        have e4 : cw ^ ((2 * (κ0 + κf) + 1 : ℕ) : ℤ) = cw ^ ((2 * (κ0 + κf) : ℕ) : ℤ) * cw := by
          rw [zpow_natCast, zpow_natCast, pow_succ]
        rw [e4, mul_assoc] at e2
        have e5 := mul_left_cancel₀ (zpow_ne_zero _ hw) e2
        rw [← e5, ← mul_assoc, zpow_neg, zpow_one, inv_mul_cancel₀ hw, one_mul]
      | zero => exact ⟨0, by simp [be]⟩
      | add a b _ _ ha hb =>
        obtain ⟨a', ha'⟩ := ha
        obtain ⟨b', hb'⟩ := hb
        exact ⟨a' + b', by rw [map_add, map_add, be_add_right, ha', hb']⟩
      | smul t a _ ha =>
        obtain ⟨a', ha'⟩ := ha
        exact ⟨t * a', by rw [← algebraMap_smul Kf t a, map_smul, be_smulK_right, ← ha', map_mul]⟩
    have := key _ (hon (b3 G hG))
    rwa [Ψ0.symm_apply_apply] at this
end Formalism.MainNotions.TestSideCounting
