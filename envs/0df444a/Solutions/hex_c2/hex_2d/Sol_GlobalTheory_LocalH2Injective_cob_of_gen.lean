-- Prove2me | solution 1 for GlobalTheory.LocalH2Injective.cob_of_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T05:36:57.716869+00:00
-- url     : https://prove2.me/submissions/ae04ec48-89e2-4d13-beb3-42348e36b3a2

import Mathlib
import Definitions.hex_cc.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsFCocIff
import Definitions.hex_27.hex_21.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__PoitouTateNineTermTransgressionZeroApply_433ca0b5d42a991a
import Definitions.hex_21.hex_6c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__CohDimTwoLocalOfLocalFiniteness_b2c2e165733ad400
import Definitions.hex_6b.hex_81.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ContinuousCycMod_abd9886c27059cc0
import Definitions.hex_1e.hex_84.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_H2EquivOfTorsionCharacter
import Definitions.hex_5b.hex_02.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CobOfGen
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_a3.hex_75.Thm_GlobalTheory_TateTop_finite_span
import Theorems.hex_60.hex_b0.Thm_GlobalTheory_TateTop_isCoc_cob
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
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys GlobalTheory.SelFun GlobalTheory.Published GlobalTheory.ResSel GlobalTheory.ResDual
noncomputable section
open GlobalTheory GlobalTheory.LocalH2Injective
open GlobalTheory.TateTop
namespace GlobalTheory.LocalH2Injective
theorem _root_.solution {l : ℕ} [Fact l.Prime] {Γ : Type} [Group Γ] [TopologicalSpace Γ]
    [ContinuousMul Γ] [CompactSpace Γ] {χ : Γ →* ℤ_[l]ˣ} (hχ : Continuous fun g => (χ g : ℤ_[l]))
    (hG : ∀ r, ∃ c, GlobalTheory.TateTop.Gen χ (r + 1) c)
    {B' B : Type} [AddCommGroup B'] [Module ℤ_[l] B'] [Finite B'] [AddCommGroup B] [Module ℤ_[l] B]
    (f : B' →ₗ[ℤ_[l]] B) (hf : Function.Injective f)
    (htor : ∀ b : B, ∃ n : ℕ, (l : ℤ_[l]) ^ n • b = 0) (z : Γ × Γ → B') (c : Γ → B)
    (hc : IsLocallyConstant c) (hz : ∀ p, f (z p) = cob χ c p) :
    ∃ c' : Γ → B', IsLocallyConstant c' ∧ ∀ p, z p = cob χ c' p := by
  classical
  have hfinS : (Set.range c ∪ Set.range f).Finite := hc.range_finite.union (Set.finite_range f)
  obtain ⟨r, hfin, hkill⟩ := finite_span (l := l) htor hfinS
  set M := Submodule.span ℤ_[l] (Set.range c ∪ Set.range f) with hMdef
  have : Finite M := hfin
  have hM : ∀ m : M, (l : ℤ_[l]) ^ (r + 1) • m = 0 := fun m => by
    rw [pow_succ', mul_smul, hkill m, smul_zero]
  let fM : B' →ₗ[ℤ_[l]] M :=
    f.codRestrict M (fun b => Submodule.subset_span (Or.inr ⟨b, rfl⟩))
  have hfM : Function.Injective fM := fun a b hab => hf (congrArg Subtype.val hab)
  let cM : Γ → M := fun g => ⟨c g, Submodule.subset_span (Or.inl ⟨g, rfl⟩)⟩
  have hcM : IsLocallyConstant cM := IsLocallyConstant.desc cM Subtype.val hc Subtype.val_injective
  have hB' : ∀ b : B', (l : ℤ_[l]) ^ (r + 1) • b = 0 := by
    intro b
    apply hfM
    rw [map_smul, map_zero, hM]
  have hfz : (fun p => fM (z p)) = cob χ cM := by
    funext p
    apply Subtype.ext
    simp [fM, cM, cob, hz p]
  have hcoc := isCoc_cob hχ hM hcM
  have hzc : IsCoc χ z := by
    refine ⟨IsLocallyConstant.desc z fM (by rw [show ⇑fM ∘ z = fun p => fM (z p) from rfl, hfz]; exact hcoc.1) hfM, ?_⟩
    intro g h k
    apply hfM
    have e := hcoc.2 g h k
    rw [← hfz] at e
    simpa only [map_sub, map_add, map_smul, map_zero] using e
  obtain ⟨g0, hg0⟩ := hG r
  obtain ⟨x, b, hb, hzb⟩ := (hg0 B' hB').2.1 z hzc
  have hx : fM x = 0 := by
    refine (hg0 M hM).2.2 (fM x) (fun g => cM g - fM (b g))
      (hcM.comp₂ (hb.comp fM) (· - ·)) ?_
    intro p
    have h2 : fM (z p) = cob χ cM p := congrFun hfz p
    calc g0 p • fM x = fM (z p) - fM (cob χ b p) := by
          rw [hzb p, map_add, map_smul, add_sub_cancel_right]
      _ = cob χ cM p - cob χ (fun g => fM (b g)) p := by
          rw [h2]; simp only [cob, map_add, map_sub, map_smul]
      _ = cob χ (fun g => cM g - fM (b g)) p := by
          simp only [cob, smul_sub]; abel
  have hx0 : x = 0 := hfM (by rw [hx, map_zero])
  exact ⟨b, hb, fun p => by rw [hzb p, hx0, smul_zero, zero_add]⟩
end GlobalTheory.LocalH2Injective
