-- Prove2me | solution 1 for GlobalTheory.ExtDict.closed_eq_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T01:02:18.412903+00:00
-- url     : https://prove2.me/submissions/0ba0aeed-721a-4ad7-bdf6-c48393fa1bbd

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_29.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicCharacterPadicBasicProperties
import Definitions.hex_5b.hex_47.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCyclotomicTowerLevelGeneratorProperties
import Definitions.hex_fe.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemFixingSubgroupMaxUnramifiedOfMemLocalGalois
import Theorems.hex_8f.hex_92.Thm_GlobalTheory_ExtDict_exists_level
import Theorems.hex_2b.hex_2b.Thm_GlobalTheory_ExtDict_mem_fixingSubgroup_maxUnramified_of_mem_localGalois
import Theorems.hex_cd.hex_52.Thm_GlobalTheory_ExtDict_cyclotomicTowerLevelGaloisSubgroup_le_fixingUnramified
import Theorems.hex_43.hex_0a.Thm_GlobalTheory_ExtDict_exists_teich
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_d5.hex_01.Thm_GlobalTheory_Cyc_cyc_basic
import Theorems.hex_8a.hex_fd.Thm_GlobalTheory_Cyc_gen_dense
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
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc
open TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.ExtDict
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.ExtDict
theorem _root_.solution (act : GQ l →* (PadicComplex l ≃+* PadicComplex l)) (χ : GQ l →* ℚ_[l]ˣ)
    (hact : IsActC act) (hχ : IsCyc χ) (K : FinExt l) (h2 : l = 2 → GK K ≤ Gj K 2)
    (d : ℕ) (hd0 : 0 < d) (hd : ∀ g : ↥(GK K), (∃ k, 0 < k ∧ χ g ^ k = 1) → χ g ^ d = 1)
    (γ : ↥(GK K)) (hγ : ∀ g : ↥(GK K), ‖(χ g : ℚ_[l]) ^ d - 1‖ ≤ ‖(χ γ : ℚ_[l]) ^ d - 1‖)
    (A : Subgroup ↥(GK K)) (hA : IsClosed (A : Set ↥(GK K)))
    (hAt : ∀ g : ↥(GK K), (∃ k, 0 < k ∧ χ g ^ k = 1) → g ∈ A) (hAγ : γ ∈ A) (g : ↥(GK K)) :
    g ∈ A := by
  obtain ⟨hn, hc, hb⟩ := cyc_basic l χ hχ
  have hl2 := (Fact.out : l.Prime).two_le
  by_cases h0 : (χ γ : ℚ_[l]) ^ d - 1 = 0
  · have := hγ g
    rw [h0, norm_zero, norm_le_zero_iff, sub_eq_zero] at this
    exact hAt g ⟨d, hd0, Units.ext (by simpa using this)⟩
  obtain ⟨j, hj, hjγ⟩ : ∃ j, Lev l j ∧ ‖(χ γ : ℚ_[l]) ^ d - 1‖ ≤ (l : ℝ) ^ (-(j : ℤ)) := by
    by_cases hl : l = 2
    · refine ⟨2, ⟨by norm_num, fun _ => le_rfl⟩, ?_⟩
      have := ((hb K _ (mem_fixingSubgroup_maxUnramified_of_mem_localGalois K (γ ^ d).2)).1 2).1 (h2 hl (γ ^ d).2)
      simpa using this
    · refine ⟨1, ⟨le_rfl, fun h => absurd h hl⟩, ?_⟩
      obtain ⟨β, hβ, hβ1⟩ := exists_teich χ hχ K γ
      have h3 := hd β ⟨l - 1, by omega, hβ⟩
      have h4 := (Gj K 1).pow_mem ((Gj K 1).inv_mem hβ1) d
      have h5 := ((hb K _ (cyclotomicTowerLevelGaloisSubgroup_le_fixingUnramified K 1 h4)).1 1).1 h4
      have h6 : χ (((β * γ⁻¹ : ↥(GK K)) : GQ l)⁻¹ ^ d) = χ γ ^ d := by
        simp [mul_pow, h3]
      rw [h6] at h5
      simpa using h5
  obtain ⟨j', hj', e⟩ := exists_level _ h0 j hjγ
  have hL : Lev l j' := ⟨hj.1.trans hj', fun h2 => (hj.2 h2).trans hj'⟩
  have hmem : ∀ a : ↥(GK K), ((a ^ d : ↥(GK K)) : GQ l) ∈ Gj K j' := fun a =>
    ((hb K _ (mem_fixingSubgroup_maxUnramified_of_mem_localGalois K (a ^ d).2)).1 j').2 (by simpa [← e] using hγ a)
  have hgen : IsGen χ K j' ((γ ^ d : ↥(GK K)) : GQ l) := ⟨hmem γ, by simpa using e⟩
  have hcl := ((gen_dense l act χ hact hχ K j' hL).2 _ hgen).2.2 (hmem g)
  have hP : IsClosed ((fun a : ↥(GK K) => (χ a : ℚ_[l]) ^ d) '' (A : Set ↥(GK K))) :=
    (hA.isCompact.image ((hc.comp continuous_subtype_val).pow d)).isClosed
  have hin := closure_minimal (t := (fun σ : GQ l => (χ σ : ℚ_[l])) ⁻¹'
      ((fun a : ↥(GK K) => (χ a : ℚ_[l]) ^ d) '' (A : Set ↥(GK K)))) (by
    rintro x ⟨h, hh, a, rfl⟩
    have h1 : χ h = 1 := (hb K h (fun x => hh ⟨x.1, (le_sup_left : K0 K ≤ Kinf K) x.2⟩)).2.1 hh
    refine ⟨γ ^ a, A.pow_mem hAγ a, ?_⟩
    simp [h1, ← pow_mul, mul_comm]) (hP.preimage hc) hcl
  obtain ⟨α, hα, hαg⟩ := hin
  have h1 : χ α ^ d = χ g ^ d := Units.ext (by simpa using hαg)
  have h3 : g * α⁻¹ ∈ A := hAt _ ⟨d, hd0, by simp [mul_pow, h1]⟩
  simpa using A.mul_mem h3 hα
end GlobalTheory.ExtDict
