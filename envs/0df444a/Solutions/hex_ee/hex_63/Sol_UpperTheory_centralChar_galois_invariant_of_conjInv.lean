-- Prove2me | solution 1 for UpperTheory.centralChar_galois_invariant_of_conjInv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-19T01:01:18.986116+00:00
-- url     : https://prove2.me/submissions/c894635b-7f92-4b28-9700-1f54739d7044

import Definitions.hex_9c.hex_fa.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_ConjInv
import Definitions.hex_c8.hex_1b.Def_GroundTheory_GlobalFields_IdeleGroups_GaloisOnAdeles_Places
import Definitions.hex_f2.hex_11.Def_GroundTheory_GlobalFields_IdeleGroups_SIdeleGroups_Galois
import Definitions.hex_e6.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DenseRangeUnits
import Definitions.hex_d6.hex_09.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_SameSatTwist
import Definitions.hex_83.hex_0b.Def_Development_AutomorphicArithmetic_WhittakerHecke_CentralCharGaloisInvariantOfConjInv
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_94.hex_8f.Thm_Formalism_IndefR_FWT_IsModelBaseFrameFamily_mul
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_b9.hex_84.Thm_Formalism_L2_Host_HChar_IsUnitary_inv
import Theorems.hex_05.hex_47.Thm_Formalism_L2_Host_HChar_IsUnitary_mul
import Theorems.hex_6d.hex_1a.Thm_Formalism_L2_Host_HChar_LevelLe_inv
import Theorems.hex_2a.hex_12.Thm_Formalism_L2_Host_HChar_LevelLe_mul
import Theorems.hex_b4.hex_c8.Thm_Formalism_L2_Host_HChar_ResEta_mul
import Theorems.hex_9d.hex_77.Thm_Formalism_L2_Host_HChar_TrivOn_inv
import Theorems.hex_a8.hex_18.Thm_Formalism_L2_Host_HChar_TrivOn_mul
import Theorems.hex_e5.hex_e8.Thm_Formalism_L2_Host_HChar_UnrAt_inv
import Theorems.hex_e3.hex_0d.Thm_Formalism_L2_Host_HChar_UnrAt_mul
import Theorems.hex_a7.hex_97.Thm_Formalism_L2_Host_unif_spec
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_ae.hex_65.Thm_Formalism_L2_Pj_LawsCore_mul
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_63.hex_b8.Thm_GlobalTheory_BesselChar_Unip_inv
import Theorems.hex_91.hex_a0.Thm_GlobalTheory_BesselChar_Unip_mul
import Theorems.hex_69.hex_73.Thm_GlobalTheory_CuspRep_CG_IsLoc_loc
import Theorems.hex_36.hex_1d.Thm_GlobalTheory_FrobDense_eq_one_of_away
import Theorems.hex_cf.hex_e5.Thm_GlobalTheory_FrobDense_eq_one_of_unif
import Theorems.hex_9b.hex_6f.Thm_GlobalTheory_Grow_ModGrowthExp_mul
import Theorems.hex_f4.hex_c0.Thm_GlobalTheory_Grow_ModGrowth_mul
import Theorems.hex_d1.hex_e7.Thm_GlobalTheory_HeckeGal_IsLAdicOf_inv
import Theorems.hex_4b.hex_08.Thm_GlobalTheory_HeckeGal_IsLAdicOf_mul
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_2a.hex_e6.Thm_GlobalTheory_LFun_UnrAt_inv
import Theorems.hex_b5.hex_55.Thm_GlobalTheory_LFun_UnrAt_mul
import Theorems.hex_58.hex_cd.Thm_GlobalTheory_LFun_val_mul
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_ba.hex_de.Thm_GlobalTheory_LocGL_IsTameLift_mul
import Theorems.hex_47.hex_53.Thm_GlobalTheory_MeanDual_Carries_mul
import Theorems.hex_ee.hex_9a.Thm_GlobalTheory_Mem_Chr_HChar_IsUnitary_inv
import Theorems.hex_52.hex_44.Thm_GlobalTheory_Mem_Chr_HChar_IsUnitary_mul
import Theorems.hex_44.hex_2b.Thm_GlobalTheory_Mem_Chr_HChar_LevelLe_inv
import Theorems.hex_61.hex_23.Thm_GlobalTheory_Mem_Chr_HChar_LevelLe_mul
import Theorems.hex_f8.hex_ed.Thm_GlobalTheory_Mem_Chr_HChar_ResEta_mul
import Theorems.hex_c5.hex_c0.Thm_GlobalTheory_Mem_Chr_HChar_TrivOn_inv
import Theorems.hex_89.hex_51.Thm_GlobalTheory_Mem_Chr_HChar_TrivOn_mul
import Theorems.hex_fa.hex_0b.Thm_GlobalTheory_Mem_Chr_HChar_UnrAt_inv
import Theorems.hex_ee.hex_fe.Thm_GlobalTheory_Mem_Chr_HChar_UnrAt_mul
import Theorems.hex_a2.hex_8c.Thm_GlobalTheory_Mem_Chr_unif_spec
import Theorems.hex_8d.hex_d8.Thm_GlobalTheory_Mem_LocTriv_ev_local_ne
import Theorems.hex_f1.hex_d2.Thm_GlobalTheory_Mem_LocTriv_ev_local_self
import Theorems.hex_13.hex_16.Thm_GlobalTheory_Mem_Th_RecFun_RowIsom_injective
import Theorems.hex_9d.hex_03.Thm_GlobalTheory_Mem_UnrAe_finite_ramified
import Theorems.hex_99.hex_ed.Thm_GlobalTheory_OrbitTerm_FixesFirst_inv
import Theorems.hex_a0.hex_3c.Thm_GlobalTheory_OrbitTerm_FixesFirst_mul
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_e6.hex_57.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_mul
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_b2.hex_34.Thm_GlobalTheory_SmGL_IsSmoothChar_inv
import Theorems.hex_f1.hex_6f.Thm_GlobalTheory_SmGL_IsSmoothChar_mul
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_2e.hex_43.Thm_GlobalTheory_SplitHecke_GInt_inv
import Theorems.hex_55.hex_56.Thm_GlobalTheory_SplitHecke_GInt_mul
import Theorems.hex_ac.hex_8d.Thm_GlobalTheory_SplitHecke_IntM_mul
import Theorems.hex_e3.hex_2c.Thm_GlobalTheory_StepData_IntM_mul
import Theorems.hex_e2.hex_fc.Thm_GlobalTheory_WeylGL_IntM_mul
import Theorems.hex_98.hex_e4.Thm_GroundTheory_Automorphic_BanachRep_comp_apply
import Theorems.hex_ac.hex_50.Thm_GroundTheory_Automorphic_FourierWhittaker_IsLastRowUnit_inv
import Theorems.hex_c7.hex_ab.Thm_GroundTheory_Automorphic_HarishChandra_TopClose_mul
import Theorems.hex_2f.hex_f6.Thm_GroundTheory_Automorphic_HarishChandra_TopClose_prod
import Theorems.hex_43.hex_54.Thm_GroundTheory_Automorphic_Reduction_IsUnitriangular_mul
import Theorems.hex_55.hex_b0.Thm_GroundTheory_Automorphic_Sobolev_HasOrder_comp
import Theorems.hex_9a.hex_48.Thm_GroundTheory_Automorphic_Sobolev_IsLocal_comp
import Theorems.hex_a5.hex_9a.Thm_GroundTheory_Automorphic_Sobolev_OpBound_comp
import Theorems.hex_ca.hex_2c.Thm_GroundTheory_Automorphic_Spherical_Bdd_mul
import Theorems.hex_a0.hex_95.Thm_GroundTheory_Automorphic_Spherical_DomLE_trans
import Theorems.hex_5a.hex_0f.Thm_GroundTheory_Automorphic_Spherical_MBdd_mul
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_93.hex_69.Thm_GroundTheory_Global_AdeleBaseChange_comapPrime_eq_inv_smul
import Theorems.hex_a5.hex_cc.Thm_GroundTheory_Global_AdeleBaseChange_smul_fst
import Theorems.hex_48.hex_0f.Thm_GroundTheory_Global_AdeleBaseChange_smul_snd
import Theorems.hex_1f.hex_89.Thm_P2M_Formalism_L2_DIV_map_one__d0eedca16a10
import Theorems.hex_c0.hex_30.Thm_PositivityTheory_jumpWindows_PSmo_val_eq_prod
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_83.hex_67.Thm_ReciprocityTheory_L2DbarEstimates_CkR_mul
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_8a.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mul
import Theorems.hex_23.hex_0f.Thm_ReciprocityTheory_L2DbarEstimates_Holo_mul
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_d7.hex_58.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_mul
import Theorems.hex_cd.hex_c7.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_mul
import Theorems.hex_5e.hex_0c.Thm_UpperTheory_ConvolutionTheory_R2_M_val_mul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.LFun.val_mul
attribute [local simp] GroundTheory.Automorphic.BanachRep.comp_apply


section
open NumberField IsDedekindDomain GroundTheory.Global Formalism.L2.Host GlobalTheory.CuspRep Neutral.B1
open UpperTheory.ConvolutionTheory.RankTwoDescent
namespace UpperTheory.LocalScalarValues
open GroundTheory.Global.AdeleBaseChange GlobalTheory.Mem.LocTriv
variable {E : Type} [Field E] [NumberField E]
private theorem loc_eq_val (ψ : HChar E) (w : HeightOneSpectrum (𝓞 E)) (hu : ψ.UnrAt w)
    (y : (w.adicCompletion E)ˣ) (hy : IsUnifAt w y) : ψ.loc w y = ψ.val w := by
  have h2 := unif_spec w
  have h3 := hu (y * (atFin w (unif w))⁻¹) (by
    unfold IsUnitAt
    unfold IsUnifAt at hy h2
    rw [Units.val_mul, Units.val_inv_eq_inv_val, map_mul, map_inv₀, hy, h2]
    exact mul_inv_cancel₀ WithZero.exp_ne_zero)
  rw [map_mul, map_inv, mul_inv_eq_one] at h3
  exact h3
private theorem smul_local (c : E ≃ₐ[ℚ] E) (w : HeightOneSpectrum (𝓞 E)) (x : (w.adicCompletion E)ˣ) :
    ∃ x' : ((c • w).adicCompletion E)ˣ, Valued.v (x' : (c • w).adicCompletion E) = Valued.v (x : w.adicCompletion E) ∧
      c • (Neutral.B1.localIdele E w x : IdeleGroup E) = Neutral.B1.localIdele E (c • w) x' := by
  have hs : ∀ u, ((c • (Neutral.B1.localIdele E w x : IdeleGroup E) : IdeleGroup E) : AdeleRing (𝓞 E) E).2 u =
      finiteCompletionMap (c : E ≃+* E) u (ev (comapPrime (c : E ≃+* E) u) (Neutral.B1.localIdele E w x : AdeleRing (𝓞 E) E)) :=
    fun u => smul_snd c _ u
  refine ⟨Units.map (ev (c • w)) (c • (Neutral.B1.localIdele E w x : IdeleGroup E)), ?_,
    Units.ext (Prod.ext ?_ (Subtype.ext (funext fun u => ?_)))⟩
  · change Valued.v (((c • (Neutral.B1.localIdele E w x : IdeleGroup E) : IdeleGroup E) : AdeleRing (𝓞 E) E).2 (c • w)) = _
    rw [hs, valued_finiteCompletionMap, comapPrime_eq_inv_smul, inv_smul_smul, ev_local_self]
  · funext u
    change (c • ((Neutral.B1.localIdele E w x : IdeleGroup E) : AdeleRing (𝓞 E) E)).1 u = 1
    rw [smul_fst]
    exact map_one _
  · change ((c • (Neutral.B1.localIdele E w x : IdeleGroup E) : IdeleGroup E) : AdeleRing (𝓞 E) E).2 u =
      ev u (Neutral.B1.localIdele E (c • w) _ : AdeleRing (𝓞 E) E)
    by_cases hu : u = c • w
    · subst hu
      rw [ev_local_self]
      rfl
    · have h1 : comapPrime (c : E ≃+* E) u ≠ w := by
        rw [comapPrime_eq_inv_smul]
        rintro rfl
        exact hu (smul_inv_smul c u).symm
      rw [ev_local_ne hu, hs, ev_local_ne h1]
      exact map_one _
end UpperTheory.LocalScalarValues
end

set_option autoImplicit false
open NumberField IsDedekindDomain GroundTheory.Global Formalism.L2.Host GlobalTheory.CuspRep Neutral.B1
open UpperTheory.ConvolutionTheory.RankTwoDescent
open UpperTheory.LocalScalarValues
namespace UpperTheory
theorem _root_.solution :
    ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (P : CuspSub E 2) (ω : HChar E), P.HasCentChar ω → ConjInv P → ∀ (c : E ≃ₐ[ℚ] E) (z : IdeleGroup E), ω.1 (c • z) = ω.1 z := by
  intro E _ _ _ P ω hω hc c z
  let ψ : Neutral.B1.Ideles E →* ℂˣ :=
    { toFun := fun a => ω.1 (c • (a : IdeleGroup E)) * (ω.1 a)⁻¹
      map_one' := by
        rw [smul_one, map_one, inv_one, mul_one]
      map_mul' := fun a b => by
        rw [smul_mul', map_mul, map_mul, mul_inv, mul_mul_mul_comm] }
  have hψ : ∀ a, ψ a = ω.1 (c • (a : IdeleGroup E)) * (ω.1 a)⁻¹ := fun _ => rfl
  have hcont : Continuous ψ :=
    (ω.2.1.comp (continuous_const_smul c)).mul ω.2.1.inv
  have hd : ∀ k, ψ (Neutral.B1.diagUnits E k) = 1 := fun k => by
    have e : ∀ k : Eˣ, (Neutral.B1.diagUnits E k : IdeleGroup E) = IdeleGroup.diagonal E k := fun _ => Units.ext rfl
    have e2 : ∀ k : Eˣ, ω.1 (IdeleGroup.diagonal E k) = 1 := fun k => (congrArg ω.1 (e k)).symm.trans (ω.2.2 k)
    rw [hψ, e, smul_diagonal, e2, e2, inv_one, mul_one]
  have hev : ∀ᶠ w : HeightOneSpectrum (𝓞 E) in Filter.cofinite, ω.UnrAt w ∧ ω.UnrAt (c • w) ∧
      ∀ w' : HeightOneSpectrum (𝓞 E), w'.under (𝓞 ℚ) = w.under (𝓞 ℚ) →
        ∃ B, (CG.mk P).HasSat w B ∧ (CG.mk P).HasSat w' B := by
    have h1 := Filter.eventually_cofinite.2 (GlobalTheory.Mem.UnrAe.finite_ramified ω)
    have h2 := (MulAction.injective c).tendsto_cofinite.eventually h1
    filter_upwards [h1, h2, hc] with w a b d using ⟨a, b, d⟩
  have h1 : ψ = 1 := GlobalTheory.FrobDense.eq_one_of_away ψ hcont hd (Filter.eventually_cofinite.1 hev).toFinset
    fun w hw y => by
      have hw' := not_not.1 (fun h => hw ((Set.Finite.mem_toFinset _).2 h))
      obtain ⟨hu, hu', hs⟩ := hw'
      refine GlobalTheory.FrobDense.eq_one_of_unif (ψ.comp (Neutral.B1.localIdele E w)) (fun x hx => ?_) y
      obtain ⟨x', hv, he⟩ := smul_local c w x
      obtain ⟨B, hB, hB'⟩ := hs (c • w) (HeightOneSpectrum.ext (Ideal.under_smul (𝓞 ℚ) w.asIdeal c))
      have e1 : ω.1 (Neutral.B1.localIdele E w x) = B.prod :=
        (loc_eq_val ω w hu x hx).trans (PositivityTheory.jumpWindows.PSmo.val_eq_prod hω hB)
      have e2 : ω.1 (Neutral.B1.localIdele E (c • w) x') = B.prod :=
        (loc_eq_val ω (c • w) hu' x' (hv.trans hx)).trans (PositivityTheory.jumpWindows.PSmo.val_eq_prod hω hB')
      rw [MonoidHom.comp_apply, hψ, he, e1, e2, mul_inv_cancel]
  have h2 : ψ z = 1 := by rw [h1]; rfl
  rw [hψ, mul_inv_eq_one] at h2
  exact h2
end UpperTheory
