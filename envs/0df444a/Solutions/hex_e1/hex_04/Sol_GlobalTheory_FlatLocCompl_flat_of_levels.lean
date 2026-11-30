-- Prove2me | solution 1 for GlobalTheory.FlatLocCompl.flat_of_levels
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T04:41:38.21919+00:00
-- url     : https://prove2.me/submissions/a0e3848a-e3b4-4cc3-b7c6-3127ab12f8cb

import Mathlib
import Definitions.hex_2f.hex_f3.Def_Formalism_SharpRestriction_LevelLetterCocycles_UsedLocalConclusion
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_e2.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FlatOverProductPowerSeriesRing
import Theorems.hex_4e.hex_9c.Thm_GlobalTheory_FlatLocCompl_mem_pow_smul_top_iff
import Theorems.hex_f7.hex_d4.Thm_GlobalTheory_FlatLocCompl_mem_pow_smul_top_self_iff
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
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
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL Formalism.MainNotions.DeltaInvariantLattices
open GlobalTheory GlobalTheory.FlatLocCompl
namespace GlobalTheory.FlatLocCompl
theorem _root_.solution {B E : Type} [CommRing B] [IsNoetherianRing B] [CommRing E] [Algebra B E] (p : B)
    (hc : IsAdicComplete (Ideal.span {algebraMap B E p}) E)
    (hinj : ∀ (b : B) (k : ℕ), algebraMap B E b ∈ Ideal.span {(algebraMap B E p) ^ k} →
      b ∈ Ideal.span {p ^ k})
    (hden : ∀ (y : E) (k : ℕ), ∃ b : B, algebraMap B E b - y ∈ Ideal.span {(algebraMap B E p) ^ k}) :
    Module.Flat B E := by
  set I : Ideal B := Ideal.span {p} with hI
  haveI : IsAdicComplete I E := by
    rw [← IsAdicComplete.map_algebraMap_iff (S := E)]
    rwa [hI, Ideal.map_span, Set.image_singleton]
  let f : B →ₗ[B] E := Algebra.linearMap B E
  have hle : ∀ k, (I ^ k • ⊤ : Submodule B B) ≤ (I ^ k • ⊤ : Submodule B E).comap f := by
    intro k z hz
    rw [Submodule.mem_comap, mem_pow_smul_top_iff]
    rw [mem_pow_smul_top_self_iff, Ideal.mem_span_singleton] at hz
    obtain ⟨c, rfl⟩ := hz
    exact Ideal.mem_span_singleton.2 ⟨algebraMap B E c, by simp [f, map_pow]⟩
  let fk : ∀ k : ℕ, AdicCompletion I B →ₗ[B] E ⧸ (I ^ k • ⊤ : Submodule B E) := fun k =>
    (Submodule.mapQ _ _ f (hle k)) ∘ₗ AdicCompletion.eval I B k
  have hfk : ∀ {m n : ℕ} (hmn : m ≤ n), Submodule.factorPow I E hmn ∘ₗ fk n = fk m := by
    intro m n hmn
    refine LinearMap.ext fun x => ?_
    simp only [fk, LinearMap.comp_apply, AdicCompletion.eval_apply]
    rw [← AdicCompletion.transitionMap_comp_eval_apply I B hmn x]
    obtain ⟨b, hb⟩ := Submodule.Quotient.mk_surjective _ (x.val n)
    rw [← hb]
    rfl
  let G : AdicCompletion I B →ₗ[B] E := IsAdicComplete.lift I fk hfk
  have hG : ∀ k x, Submodule.Quotient.mk (p := (I ^ k • ⊤ : Submodule B E)) (G x) = fk k x :=
    fun k x => IsAdicComplete.mk_lift I hfk k x
  have hbij : Function.Bijective G := by
    constructor
    · rw [injective_iff_map_eq_zero]
      intro x hx
      ext k
      have h1 := hG k x
      rw [hx, Submodule.Quotient.mk_zero] at h1
      obtain ⟨b, hb⟩ := Submodule.Quotient.mk_surjective _ (x.val k)
      have h2 : fk k x = Submodule.Quotient.mk (f b) := by
        simp only [fk, LinearMap.comp_apply, AdicCompletion.eval_apply, ← hb]; rfl
      rw [h2, eq_comm, Submodule.Quotient.mk_eq_zero, mem_pow_smul_top_iff] at h1
      rw [← hb, AdicCompletion.val_zero_apply, Submodule.Quotient.mk_eq_zero, mem_pow_smul_top_self_iff]
      exact hinj b k h1
    · intro y
      choose b hb using fun k => hden y k
      have hcau : ∀ k, b k ≡ b (k + 1) [SMOD (I ^ k • ⊤ : Submodule B B)] := by
        intro k
        rw [SModEq.sub_mem, mem_pow_smul_top_self_iff]
        apply hinj
        have h3 : algebraMap B E (b k - b (k + 1)) =
            (algebraMap B E (b k) - y) - (algebraMap B E (b (k + 1)) - y) := by rw [map_sub]; ring
        rw [h3]
        refine Ideal.sub_mem _ (hb k) ?_
        refine Ideal.span_singleton_le_span_singleton.2 ?_ (hb (k + 1))
        exact pow_dvd_pow _ (Nat.le_succ k)
      refine ⟨AdicCompletion.mk I B (AdicCompletion.AdicCauchySequence.mk I B b hcau), ?_⟩
      rw [IsHausdorff.eq_iff_smodEq (I := I)]
      intro k
      rw [SModEq, hG]
      change Submodule.Quotient.mk (f (b k)) = Submodule.Quotient.mk y
      rw [← SModEq, SModEq.sub_mem, mem_pow_smul_top_iff]
      exact hb k
  exact Module.Flat.of_linearEquiv (LinearEquiv.ofBijective G hbij).symm
end GlobalTheory.FlatLocCompl
