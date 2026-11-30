-- Prove2me | solution 1 for GlobalTheory.LevelIsometry.exists_isometry_mod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T04:18:37.21251+00:00
-- url     : https://prove2.me/submissions/3a9e69a7-23dd-4074-bda7-8b37a7490267

import Mathlib
import Definitions.hex_bd.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Jets_EmbShortThLeThetaPlain
import Definitions.hex_dd.hex_aa.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ThetaLeMsupOfSetC
import Definitions.hex_a6.hex_03.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_WeightedPrimeSumBound
import Definitions.hex_e4.hex_1f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_LatOfLamSt
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_91.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsFormEqOne
import Definitions.hex_1b.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ModNOfDvdModulus
import Definitions.hex_70.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsCompletedIsometryInducingHalfLevelAutomorp
import Theorems.hex_26.hex_ba.Thm_GlobalTheory_LevelIsometry_bar_bar
import Theorems.hex_cf.hex_83.Thm_GlobalTheory_LevelIsometry_modN_smul_of_mem
import Theorems.hex_74.hex_4d.Thm_GlobalTheory_LevelIsometry_modN_smul_of_mem_smul
import Theorems.hex_da.hex_8d.Thm_GlobalTheory_LevelIsometry_dvd_form_right
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_1c.hex_1f.Thm_Formalism_L2_Pj_liftLa_spec
import Theorems.hex_ca.hex_b4.Thm_Formalism_MainNotions_FormalGroupSystem_NumCmp_k5
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_d1.hex_c5.Thm_GlobalTheory_SimLift_exists_rep
import Theorems.hex_b5.hex_eb.Thm_GlobalTheory_SimLift_form_skew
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
open NumberField IsDedekindDomain AlgebraicGeometry CategoryTheory Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.DIV.Cons Formalism.L2.Pj Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.DivisionValues Formalism.EigenvalueLevelCeiling
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Datum Level Moduli Coeff SABMap)
open GlobalTheory.FormTies
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.LevelIsometry
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Host Sim)
open GlobalTheory.SimLift GlobalTheory.SimAlg
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} (D : Datum H)
namespace GlobalTheory.LevelIsometry
theorem _root_.solution (l : Level H) (γ : LaMod D l ≃ₗ[𝓞 E] LaMod D l) :
    ∃ F : D.La →ₗ[𝓞 E] D.La, IsSimMod D l.M F 1 ∧
      ∀ x, F x - liftLa γ x ∈ l.Mb • (⊤ : Submodule (𝓞 E) D.La) := by
  obtain ⟨e', he', e, he, hee⟩ := Submodule.mem_sup.1
    (show (1 : 𝓞 E) ∈ l.Mb ⊔ l.Mb.map (H.bar : 𝓞 E →+* 𝓞 E) by rw [l.coprime]; trivial)
  have hbe' : H.bar e' ∈ l.Mb.map (H.bar : 𝓞 E →+* 𝓞 E) := Ideal.mem_map_of_mem (H.bar : 𝓞 E →+* 𝓞 E) he'
  have hbe : H.bar e ∈ l.Mb := by
    have h2 := Ideal.mem_map_of_mem (H.bar : 𝓞 E →+* 𝓞 E) he
    have h3 : (H.bar : 𝓞 E →+* 𝓞 E).comp (H.bar : 𝓞 E →+* 𝓞 E) = RingHom.id _ := RingHom.ext bar_bar
    rwa [Ideal.map_map, h3, Ideal.map_id] at h2
  have hb1 : H.bar e' + H.bar e = 1 := by rw [← map_add, hee, map_one]
  have m1 : H.bar e * e ∈ Ideal.span {(l.M : 𝓞 E)} := by
    rw [← l.prod]; exact Ideal.mul_mem_mul hbe he
  have m2 : H.bar e' * e' ∈ Ideal.span {(l.M : 𝓞 E)} := by
    rw [← l.prod, _root_.mul_comm (H.bar e')]; exact Ideal.mul_mem_mul he' hbe'
  set f := liftLa γ with hf
  set g := liftLa γ.symm with hg
  have hgf : ∀ b, g (f b) - b ∈ l.Mb • (⊤ : Submodule (𝓞 E) D.La) := fun b =>
    (Submodule.Quotient.eq _).1 (by
      have h1 := liftLa_spec γ.symm (f b)
      rw [hf, liftLa_spec γ b, LinearEquiv.symm_apply_apply] at h1
      exact h1)
  obtain ⟨h, hh⟩ := exists_rep D (fun a b => D.EF a (g b)) (fun a a' b => by simp)
    (fun a b b' => by simp) (fun c a b => by rw [g.map_smul, D.adj])
  have key : ∀ a b, (l.M : ℤ) ∣ D.EF (e' • h a) (e • f b) - D.EF a ((H.bar e' * e) • b) := fun a b => by
    rw [D.adj, hh, g.map_smul, g.map_smul, ← map_sub, mul_smul, ← smul_sub, ← smul_sub, smul_comm]
    exact dvd_form_right D a (modN_smul_of_mem_smul D l he (Submodule.smul_mem _ _ (hgf b)))
  refine ⟨e • f + e' • h, ⟨isCoprime_one_left, fun a b => ?_⟩, fun x => ?_⟩
  · have k1 := key a b
    have k2 := key b a
    rw [form_skew D (e' • h b), form_skew D b, D.adj (H.bar e' * e), map_mul, bar_bar] at k2
    have k3 : (l.M : ℤ) ∣ D.EF (e • f a) (e • f b) := by
      rw [D.adj, ← mul_smul]; exact dvd_form_right D _ (modN_smul_of_mem D l m1 _)
    have k4 : (l.M : ℤ) ∣ D.EF (e' • h a) (e' • h b) := by
      rw [D.adj, ← mul_smul]; exact dvd_form_right D _ (modN_smul_of_mem D l m2 _)
    have k5 := dvd_form_right D a (modN_smul_of_mem D l (Ideal.add_mem _ m1 m2) b)
    have k6 : D.EF a b = D.EF a ((H.bar e * e + H.bar e' * e') • b) + D.EF a ((H.bar e' * e) • b) +
        D.EF a ((e' * H.bar e) • b) := by
      rw [← map_add, ← map_add, ← add_smul, ← add_smul]
      have : H.bar e * e + H.bar e' * e' + H.bar e' * e + e' * H.bar e = 1 := by
        linear_combination (e' + e) * hb1 + hee
      rw [this, one_smul]
    obtain ⟨c, hc⟩ := dvd_sub (dvd_add (dvd_add (dvd_sub k1 k2) k3) k4) k5
    refine ⟨c, ?_⟩
    simp only [LinearMap.add_apply, LinearMap.smul_apply, map_add]
    linear_combination hc - k6
  · have : (e • f + e' • h) x - f x = e' • (h x - f x) := by
      have h1 : e = 1 - e' := by linear_combination hee
      simp only [LinearMap.add_apply, LinearMap.smul_apply]
      rw [h1, sub_smul, one_smul, smul_sub]; abel
    rw [this]
    exact Submodule.smul_mem_smul he' Submodule.mem_top
end GlobalTheory.LevelIsometry
