-- Prove2me | solution 1 for GlobalTheory.TopSteps.ext_coords
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T05:30:30.271451+00:00
-- url     : https://prove2.me/submissions/cbdea733-c273-48f8-a3ba-2fe12f58f547

import Mathlib
import Definitions.hex_67.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ResBound
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_21.hex_24.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MapExactMiddle
import Definitions.hex_30.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SmulAdd
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
open GlobalTheory.PhiGam GlobalTheory.AdmLoc GlobalTheory.Models GlobalTheory.TopSteps Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
open scoped LaurentSeries PowerSeries
open GlobalTheory GlobalTheory.TopSteps
namespace GlobalTheory.TopSteps
theorem _root_.solution {k G : Type} [Field k] [Group G] (A E : Ob k G) (z : G → Fin A.m → k)
    (a : (Fin A.m → k) →ₗ[k] (Fin E.m → k)) (p : (Fin E.m → k) →ₗ[k] (Fin 1 → k)) (e : Fin E.m → k)
    (ha : IsHom A E a) (hp : IsHom E (chr 1) p) (hi : Function.Injective a) (hx : Function.Exact a p)
    (he : p e = fun _ => 1) (hz : ∀ σ, E.ρ σ e = e + a (z σ)) :
    z 1 = 0 ∧ (∀ σ τ, z (σ * τ) = A.ρ σ (z τ) + z σ) ∧
    ∃ r : (Fin E.m → k) →ₗ[k] (Fin A.m → k), (∀ x, r (a x) = x) ∧ r e = 0 ∧
      ∀ σ y, r (E.ρ σ y) = A.ρ σ (r y) + p y 0 • z σ := by
  have hpa : ∀ x, p (a x) = 0 := fun x => (hx (a x)).2 ⟨x, rfl⟩
  have hpσ : ∀ σ y, p (E.ρ σ y) = p y := by
    intro σ y
    rw [hp σ y]
    simp [chr]
  have hdec : ∀ y, ∃ x, a x = y - p y 0 • e := by
    intro y
    refine (hx _).1 ?_
    funext i
    rw [Subsingleton.elim i 0]
    simp [he]
  refine ⟨?_, ?_, ?_⟩
  · apply hi
    have h := hz 1
    rw [map_one] at h
    change e = e + a (z 1) at h
    rw [map_zero]
    calc a (z 1) = (e + a (z 1)) - e := by abel
      _ = 0 := by rw [← h, sub_self]
  · intro σ τ
    apply hi
    have h1 : E.ρ (σ * τ) e = E.ρ σ (E.ρ τ e) := by rw [map_mul]; rfl
    have key : e + a (z (σ * τ)) = e + (a (A.ρ σ (z τ)) + a (z σ)) := by
      rw [← hz (σ * τ), h1, hz τ, map_add, hz σ, ← ha σ (z τ)]
      abel
    rw [map_add]
    exact add_left_cancel key
  · obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective a (LinearMap.ker_eq_bot.mpr hi)
    have hga : ∀ x, g (a x) = x := fun x => by
      simpa using LinearMap.congr_fun hg x
    obtain ⟨r, hr⟩ : ∃ r : (Fin E.m → k) →ₗ[k] (Fin A.m → k), ∀ y, r y = g (y - p y 0 • e) :=
      ⟨g ∘ₗ (LinearMap.id - ((LinearMap.proj (0 : Fin 1)).comp p).smulRight e), fun y => by simp⟩
    have har : ∀ y, a (r y) = y - p y 0 • e := by
      intro y
      obtain ⟨x, hx'⟩ := hdec y
      rw [hr, ← hx', hga]
    refine ⟨r, fun x => ?_, ?_, fun σ y => ?_⟩
    · rw [hr, hpa]
      simp [hga]
    · rw [hr, he]
      simp
    · apply hi
      have h1 : a (r (E.ρ σ y)) = E.ρ σ y - p y 0 • e := by rw [har, hpσ]
      have h2 : a (A.ρ σ (r y) + p y 0 • z σ) = E.ρ σ y - p y 0 • e := by
        rw [map_add, map_smul, ha σ (r y), har, map_sub, map_smul, hz σ, smul_add]
        abel
      rw [h1, h2]
end GlobalTheory.TopSteps
