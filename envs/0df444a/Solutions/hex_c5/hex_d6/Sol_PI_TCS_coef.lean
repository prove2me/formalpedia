-- Prove2me | solution 1 for PI.TCS.coef
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T12:29:33.355053+00:00
-- url     : https://prove2.me/submissions/79552923-dfab-4db0-9c0c-bf6163691c12

import Mathlib
import Definitions.hex_49.hex_5c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermCarrierStability_FrameMemLocP
import Definitions.hex_be.hex_b0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermCarrierStability_AdmissibleStableUnderFrameChange
import Theorems.hex_5b.hex_5d.Thm_PI_TCS_coef_exists
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_12.hex_b4.Thm_PI_TCS_frame_castSucc
import Theorems.hex_c1.hex_70.Thm_PI_TCS_frame_mem_locP
import Theorems.hex_83.hex_39.Thm_PI_TCS_lin_osmul
import Theorems.hex_a4.hex_fb.Thm_PI_TCS_mem_locP
import Theorems.hex_a4.hex_c8.Thm_PI_TCS_osmul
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
open scoped Classical
open PI PI.TCS
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
namespace PI.TCS
theorem _root_.solution {T : E} (Λ : Submodule (𝓞 E) S.V) (g : ℕ) (F : LFlag S r T) (hz : F.fl.z ∈ Λ)
    (hc : IsFixedConv Λ g F) (n : S.V ≃ₗ[E] S.V) (hn : n ∈ NLam Λ F) :
    ∃ B : Matrix (Fin (r + 1)) (Fin (r + 1)) E, UT B ∧ (∀ b, n (frame F b) = frE (frame F) B b) ∧
      ∀ P : HeightOneSpectrum (𝓞 E), ((g : 𝓞 E) ∈ P.asIdeal) →
        ∀ a b, (haveI := P.isPrime; B a b ∈ locInt P.asIdeal) := by
  obtain ⟨⟨_, hΛ⟩, h1, h2⟩ := hn
  have hnΛ : ∀ y ∈ Λ, n y ∈ Λ := by
    intro y hy
    rw [← hΛ]
    exact Submodule.mem_map_of_mem hy
  choose c hc0 hcs using coef_exists F n h1 h2
  let ν : Matrix (Fin (r + 1)) (Fin (r + 1)) E := fun a b => if h : (a : ℕ) < r then c b ⟨a, h⟩ else 0
  have hν0 : ∀ a b, b ≤ a → ν a b = 0 := by
    intro a b hba
    simp only [ν]
    split_ifs with h
    · exact hc0 b ⟨a, h⟩ (by simpa using hba)
    · rfl
  have hνsum : ∀ b, ∑ a, ν a b • frame F a = n (frame F b) - frame F b := by
    intro b
    rw [Fin.sum_univ_castSucc, ← hcs b]
    simp [ν, frame_castSucc]
  have hint : ∀ P : HeightOneSpectrum (𝓞 E), ((g : 𝓞 E) ∈ P.asIdeal) →
      ∀ b k, (haveI := P.isPrime; c b k ∈ locInt P.asIdeal) := by
    intro P hP b k
    haveI := P.isPrime
    have hf := frame_mem_locP Λ g F hz hc P hP b
    obtain ⟨s, hs, hsf⟩ := mem_locP.mp hf
    have hX : n (frame F b) - frame F b ∈ Xsp F := by
      rw [← hcs b]
      exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
    have hloc : n (frame F b) - frame F b ∈ Formalism.HermitianLatticesTheory.localization₂ P.asIdeal (XLam Λ F) := by
      refine mem_locP.mpr ⟨s, hs, ?_⟩
      refine Submodule.mem_inf.mpr ⟨?_, ?_⟩
      · rw [smul_sub, ← lin_osmul]
        exact Λ.sub_mem (hnΛ _ hsf) hsf
      · show s • (n (frame F b) - frame F b) ∈ Xsp F
        rw [osmul]
        exact Submodule.smul_mem _ _ hX
    obtain ⟨c', _, hc'1, heq⟩ := hc.1 P
    rw [heq] at hloc
    obtain ⟨t, ht, htv⟩ := mem_locP.mp hloc
    have hfun : (fun a => c' a • F.fl.e a) = F.fl.e := by
      funext a; rw [hc'1 hP a, one_smul]
    rw [hfun] at htv
    obtain ⟨o, ho⟩ := (Submodule.mem_span_range_iff_exists_fun (𝓞 E)).mp htv
    have hsum : ∑ j, ((o j : E) - (t : E) * c b j) • F.fl.e j = 0 := by
      simp only [sub_smul, Finset.sum_sub_distrib]
      rw [sub_eq_zero]
      have e1 : ∑ j, (o j : E) • F.fl.e j = ∑ j, o j • F.fl.e j := by simp only [osmul]
      rw [e1, ho, ← hcs b, osmul, Finset.smul_sum]
      simp only [smul_smul]
    have hk := Fintype.linearIndependent_iff.mp F.fl.e_indep _ hsum k
    exact ⟨t, ht, o k, by linear_combination -hk⟩
  refine ⟨1 + ν, ⟨fun a b hba => ?_, fun a => ?_⟩, fun b => ?_, fun P hP a b => ?_⟩
  · rw [Matrix.add_apply, Matrix.one_apply_ne (ne_of_lt hba).symm, hν0 a b hba.le, add_zero]
  · rw [Matrix.add_apply, Matrix.one_apply_eq, hν0 a a le_rfl, add_zero]
  · simp only [frE, Matrix.add_apply, add_smul, Finset.sum_add_distrib, hνsum b, Matrix.one_apply,
      ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    abel
  · haveI := P.isPrime
    refine Subring.add_mem _ ?_ ?_
    · rw [Matrix.one_apply]
      split_ifs
      · exact Subring.one_mem _
      · exact Subring.zero_mem _
    · simp only [ν]
      split_ifs with h
      · exact hint P hP b ⟨a, h⟩
      · exact Subring.zero_mem _
end PI.TCS
