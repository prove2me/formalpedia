-- Prove2me | solution 1 for PositivityTheory.ThKF.schur_match
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T06:01:52.562322+00:00
-- url     : https://prove2.me/submissions/b0f46b13-ea01-425b-ac82-720495510d4a

import Definitions.hex_a1.hex_8e.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_ExistsPureML
import Definitions.hex_dd.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DixmierCommutantScalar
import Definitions.hex_48.hex_38.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_CountableCompactOpen
import Theorems.hex_76.hex_ae.Thm_Formalism_BranchingDeterminantCap_OrthogonalSumAlt_main
import Theorems.hex_fe.hex_f1.Thm_Formalism_DivisionValues_OperatorNormFrames_exists_section
import Theorems.hex_36.hex_78.Thm_Formalism_DivisionValues_ReductionFirst_main
import Theorems.hex_2a.hex_a7.Thm_Formalism_IndefR_FWT_KapIs_eq
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_35.hex_54.Thm_GlobalTheory_Cartier_SecMaps_eq
import Theorems.hex_d8.hex_70.Thm_GlobalTheory_Cartier_SecMaps_on
import Theorems.hex_7e.hex_48.Thm_GlobalTheory_CharacterSumInverse_main
import Theorems.hex_3a.hex_ea.Thm_GlobalTheory_ClosedFibreTerm_main
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_e4.hex_58.Thm_GlobalTheory_CubeTop_main
import Theorems.hex_6a.hex_31.Thm_GlobalTheory_DoubleCosetIndicatorSum_main
import Theorems.hex_52.hex_bf.Thm_GlobalTheory_ExtDiv_main
import Theorems.hex_b5.hex_58.Thm_GlobalTheory_ExtendLineBundle_exists_section
import Theorems.hex_06.hex_6d.Thm_GlobalTheory_FiniteFlatKilled_main
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_7a.hex_d9.Thm_GlobalTheory_GermDiv_main
import Theorems.hex_49.hex_74.Thm_GlobalTheory_GlobalLift_exists_section
import Theorems.hex_dd.hex_c0.Thm_GlobalTheory_IntegerScalarIntegral_main
import Theorems.hex_43.hex_2e.Thm_GlobalTheory_IntegerShiftSingle_main
import Theorems.hex_6d.hex_18.Thm_GlobalTheory_IntegralCoord_main
import Theorems.hex_9e.hex_30.Thm_GlobalTheory_IntegralExpansionLocal_main
import Theorems.hex_1f.hex_37.Thm_GlobalTheory_IntegralExpansion_main
import Theorems.hex_02.hex_8f.Thm_GlobalTheory_IntegralMultiples_main
import Theorems.hex_0a.hex_bc.Thm_GlobalTheory_IrreducibleGeneralizations_main
import Theorems.hex_19.hex_f2.Thm_GlobalTheory_IsGradedMap_codRestrict
import Theorems.hex_a7.hex_06.Thm_GlobalTheory_IterationConvergence_main
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_ea.hex_5e.Thm_GlobalTheory_LatticeBoundedAction_main
import Theorems.hex_a1.hex_0c.Thm_GlobalTheory_LevelOneIdeal_main
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_cf.hex_f9.Thm_GlobalTheory_LocalNormBound_main
import Theorems.hex_a9.hex_f1.Thm_GlobalTheory_LocalNormNegOne_main
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_49.hex_c9.Thm_GlobalTheory_LowerTriangularMul_main
import Theorems.hex_5f.hex_fd.Thm_GlobalTheory_MiscellaneousLemmas_main
import Theorems.hex_57.hex_17.Thm_GlobalTheory_NatMulMemUnitaryExistence_main
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_dc.hex_b0.Thm_GlobalTheory_OrbitGrowth_main
import Theorems.hex_4f.hex_d7.Thm_GlobalTheory_PolynomialCoeffEq_main
import Theorems.hex_6e.hex_fc.Thm_GlobalTheory_PowerTwoNormLowerBound_main
import Theorems.hex_c3.hex_b5.Thm_GlobalTheory_ProductLeftMaps_main
import Theorems.hex_94.hex_82.Thm_GlobalTheory_PullIntegral_main
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_24.hex_34.Thm_GlobalTheory_SmoothForms_SecondKind_main
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_d1.hex_e7.Thm_GlobalTheory_ThickDiv_main
import Theorems.hex_17.hex_5c.Thm_GlobalTheory_TwistBC_main
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_92.hex_29.Thm_GlobalTheory_UnifUniq_exists_section
import Theorems.hex_2a.hex_21.Thm_GlobalTheory_dixmier_commutant_scalar
import Theorems.hex_55.hex_a3.Thm_P2M_GlobalTheory_ExistsNatMulIsIntegral__main_38cfb947c5e1
import Theorems.hex_00.hex_f7.Thm_PI_LocGlobInclWork_main
import Theorems.hex_f0.hex_fe.Thm_PositivityTheory_ThKF_exists_section
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_43.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_H1_SectionDivision_exists_section
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank
import Theorems.hex_cb.hex_30.Thm_UpperTheory_Reformulated_B_SelectionLemmas_main


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKF
namespace PositivityTheory.ThKF
theorem _root_.solution {Q Q' P P₂ ι : Type} [AddCommGroup Q] [Module ℂ Q] [AddCommGroup Q'] [Module ℂ Q'] [AddCommGroup P]
    [Module ℂ P] [AddCommGroup P₂] [Module ℂ P₂] [Nontrivial P₂] (S : Submodule ℂ Q) (S' : Submodule ℂ Q')
    (p : Q →ₗ[ℂ] P) (p' : Q' →ₗ[ℂ] P) (p₂ : Q →ₗ[ℂ] P₂) (p₂' : Q' →ₗ[ℂ] P₂)
    (o : S.map p = ⊤) (o' : S'.map p' = ⊤) (o₂ : S.map p₂ = ⊤) (o₂' : S'.map p₂' = ⊤)
    (k : ∀ x ∈ S, p x = 0 → p₂ x = 0) (k' : ∀ x ∈ S', p' x = 0 ↔ p₂' x = 0)
    (A : ι → S →ₗ[ℂ] Q) (A' : ι → S' → Q') (hA : ∀ i x, A i x ∈ S) (hA' : ∀ i x, A' i x ∈ S')
    (eq : ∀ i (x : S) (x' : S'), p x = p' x' → p (A i x) = p' (A' i x'))
    (eq₂ : ∀ i (x : S) (x' : S'), p₂ x = p₂' x' → p₂ (A i x) = p₂' (A' i x'))
    (irr : ∀ N : Submodule ℂ P, (∀ i (x : S), p x ∈ N → p (A i x) ∈ N) → N = ⊥ ∨ N = ⊤)
    (rk : Module.rank ℂ S ≤ Cardinal.aleph0) :
    ∃ (e : P →ₗ[ℂ] P₂) (c : ℂ), c ≠ 0 ∧ (∀ x ∈ S, e (p x) = p₂ x) ∧ ∀ x ∈ S', e (p' x) = c • p₂' x := by
  have on : ∀ {Q P : Type} [AddCommGroup Q] [Module ℂ Q] [AddCommGroup P] [Module ℂ P] {S : Submodule ℂ Q} {p : Q →ₗ[ℂ] P},
      S.map p = ⊤ → ∀ y, ∃ x : S, p x = y := fun {Q P} _ _ _ _ S p h y => by
    obtain ⟨x, hx, e⟩ : y ∈ S.map p := h ▸ Submodule.mem_top
    exact ⟨⟨x, hx⟩, e⟩
  obtain ⟨s, hs, hs'⟩ := exists_section p S
  obtain ⟨t, ht, ht'⟩ := exists_section p₂' S'
  have he : ∀ x ∈ S, p₂ (s (p x)) = p₂ x := fun x hx => by
    rw [← sub_eq_zero, ← map_sub]
    exact k _ (sub_mem (hs _) hx) (by rw [map_sub, hs' x hx, sub_self])
  have hd : ∀ x ∈ S', p' (t (p₂' x)) = p' x := fun x hx => by
    rw [← sub_eq_zero, ← map_sub]
    exact (k' _ (sub_mem (ht _) hx)).2 (by rw [map_sub, ht' x hx, sub_self])
  let ρ : ι → Module.End ℂ P := fun i => p ∘ₗ A i ∘ₗ s.codRestrict S hs
  have hρ : ∀ i (x : S), ρ i (p x) = p (A i x) := fun i x => by
    obtain ⟨x', hx'⟩ := on o' (p x)
    rw [eq i x x' hx'.symm]
    exact eq i ⟨s (p x), hs _⟩ x' ((hs' x x.2).trans hx'.symm)
  let U : Module.End ℂ P := p' ∘ₗ t ∘ₗ p₂ ∘ₗ s
  have hU : ∀ (x : S) (x' : S'), p₂ x = p₂' x' → U (p x) = p' x' := fun x x' h => by
    change p' (t (p₂ (s (p x)))) = _
    rw [he x x.2, h, hd x' x'.2]
  have rkP : Module.rank ℂ P ≤ Cardinal.aleph0 :=
    (LinearMap.rank_le_of_surjective (p.domRestrict S) fun y => on o y).trans rk
  obtain ⟨c, hc⟩ := GlobalTheory.dixmier_commutant_scalar ι P ρ rkP
    (fun N hN => irr N fun i x hx => hρ i x ▸ hN i _ hx) U fun i => LinearMap.ext fun y => by
      obtain ⟨x, rfl⟩ := on o y
      obtain ⟨x', hx'⟩ := on o₂' (p₂ x)
      obtain ⟨x₃, h₃⟩ := on o (p' x')
      rw [Module.End.mul_apply, Module.End.mul_apply, hρ, hU x x' hx'.symm, ← h₃, hρ, eq i x₃ x' h₃]
      exact hU ⟨_, hA i x⟩ ⟨_, hA' i x'⟩ (eq₂ i x x' hx'.symm)
  have main : ∀ (x : S) (x' : S'), p x = p' x' → p₂ x = c • p₂' x' := fun x x' h => by
    obtain ⟨y, hy⟩ := on o₂' (p₂ x)
    have h1 := hU x y hy.symm
    rw [hc, LinearMap.smul_apply, Module.End.one_apply, h] at h1
    have h2 := (k' _ (sub_mem y.2 (S'.smul_mem c x'.2))).1 (by rw [map_sub, map_smul, h1, sub_self])
    rw [map_sub, map_smul, sub_eq_zero] at h2
    rw [← hy, h2]
  refine ⟨p₂ ∘ₗ s, c, fun h0 => ?_, he, fun x' hx' => ?_⟩
  · obtain ⟨y, hy⟩ := exists_ne (0 : P₂)
    obtain ⟨x, rfl⟩ := on o₂ y
    obtain ⟨x', hx'⟩ := on o' (p x)
    exact hy (by rw [main x x' hx'.symm, h0, zero_smul])
  · obtain ⟨x, hx⟩ := on o (p' x')
    rw [← hx]
    exact (he x x.2).trans (main x ⟨x', hx'⟩ hx)
end PositivityTheory.ThKF
