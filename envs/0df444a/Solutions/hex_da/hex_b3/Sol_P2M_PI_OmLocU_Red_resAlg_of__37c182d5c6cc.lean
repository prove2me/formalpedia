-- Prove2me | solution 1 for P2M_PI_OmLocU_Red_resAlg_of__37c182d5c6cc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T16:03:04.82286+00:00
-- url     : https://prove2.me/submissions/e45a7c5b-2afd-4eb3-9a74-7912d7834d1b

import Mathlib
import Definitions.hex_68.hex_ee.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_IdemCases
import Definitions.hex_6b.hex_d2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_QSplitHolds
import Theorems.hex_35.hex_7c.Thm_PI_OmLocU_Red_qSplit_holds
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_79.hex_6a.Thm_PI_OmLocU_Red_sq_mem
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


section
noncomputable section
namespace PI.OmLocU.Red
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.LocVol NumberField IsDedekindDomain Formalism.UG
open PI.VolStabSW PI.OmLocU
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (ψ : AddChar (AF F) ℂ)
  (v : HeightOneSpectrum (𝓞 F))
set_option linter.deprecated false
private theorem sigma_sigma_eq_of_isCMExt (h : IsCMExt F E σ) (x : E) : σ (σ x) = x := by
  obtain ⟨-, -, -, hc⟩ := h
  let τ : E →+* ℂ := (Classical.arbitrary (NumberField.InfinitePlace E)).embedding
  apply τ.injective
  rw [hc, hc, star_star]
end PI.OmLocU.Red
end
end

set_option autoImplicit false
noncomputable section
open PI PI.OmLocU PI.OmLocU.Red
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.LocVol NumberField IsDedekindDomain Formalism.UG
open PI.VolStabSW PI.OmLocU
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (ψ : AddChar (AF F) ℂ)
  (v : HeightOneSpectrum (𝓞 F))
set_option linter.deprecated false
namespace PI.OmLocU.Red
theorem _root_.solution (hQ : ResQ σ J ψ v) (hE : EtaLink σ J ψ v) : ResAlg σ J ψ v := by
  intro hS hU ϖ hϖ
  have hcm : IsCMExt F E σ := hS.1
  haveI : v.asIdeal.IsMaximal := v.isMaximal
  letI : Field (𝓞 F ⧸ v.asIdeal) := Ideal.Quotient.field _
  obtain ⟨ρ, hρ⟩ := hQ hS hU ϖ hϖ
  have hη : etaV (E := E) v = 1 ∨ etaV (E := E) v = -1 := by
    unfold etaV
    split_ifs <;> simp
  have hlink := hE hS hU
  have hcardk : Nat.card (𝓞 F ⧸ v.asIdeal) = Ideal.absNorm v.asIdeal := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
  refine ⟨𝓞 F ⧸ v.asIdeal, inferInstance, inferInstance, hcardk, ?_⟩
  by_cases hp : (IE (E := E) v).IsPrime
  · left
    have hm1 : etaV (E := E) v = -1 := by
      rcases hη with h | h
      · exact absurd hp (hlink.mp h)
      · exact h
    refine ⟨hm1, ?_⟩
    haveI : (IE (E := E) v).IsMaximal := hp.isMaximal (Ideal.map_ne_bot_of_ne_bot v.ne_bot)
    letI : Field (QE (E := E) v) := Ideal.Quotient.field _
    have hinv : ∀ z, sigQ σ v (sigQ σ v z) = z := by
      intro z
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
      simp only [sigQ, Ideal.quotientMap_mk]
      congr 1
      apply RingOfIntegers.ext
      exact sigma_sigma_eq_of_isCMExt σ hcm (y : E)
    have hfixc : ∀ c, sigQ σ v (algebraMap (𝓞 F ⧸ v.asIdeal) (QE (E := E) v) c) =
        algebraMap (𝓞 F ⧸ v.asIdeal) (QE (E := E) v) c := by
      intro c
      obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective c
      have h1 := Ideal.Quotient.algebraMap_quotient_map_quotient (S := 𝓞 E) (p := v.asIdeal) f
      have h2 : sigO σ (algebraMap (𝓞 F) (𝓞 E) f) = algebraMap (𝓞 F) (𝓞 E) f := by
        apply RingOfIntegers.ext
        exact σ.commutes (f : F)
      calc sigQ σ v (algebraMap (𝓞 F ⧸ v.asIdeal) (QE (E := E) v) (Ideal.Quotient.mk v.asIdeal f))
          = sigQ σ v (Ideal.Quotient.mk (IE (E := E) v) (algebraMap (𝓞 F) (𝓞 E) f)) := congrArg _ h1
        _ = Ideal.Quotient.mk (IE (E := E) v) (algebraMap (𝓞 F) (𝓞 E) f) := by
            simp only [sigQ, Ideal.quotientMap_mk, h2]
        _ = _ := h1.symm
    let s : QE (E := E) v ≃ₐ[𝓞 F ⧸ v.asIdeal] QE (E := E) v :=
      { sigQ σ v with
        invFun := sigQ σ v
        left_inv := hinv
        right_inv := hinv
        commutes' := hfixc }
    have hr : Module.finrank (𝓞 F ⧸ v.asIdeal) (QE (E := E) v) = 2 := by
      rw [← hcm.2.2.1]
      exact Ideal.finrank_quotient_map v.asIdeal F E
    refine ⟨QE (E := E) v, inferInstance, inferInstance, s, ρ, fun x => hinv x, hr, ?_, hρ⟩
    intro hs
    have hfix : ∀ x, sigQ σ v x = x := fun x => AlgEquiv.ext_iff.mp hs x
    have hsq : ∀ x : QE (E := E) v, ∃ c, algebraMap (𝓞 F ⧸ v.asIdeal) (QE (E := E) v) c = x * x :=
      fun x => sq_mem σ v hcm x (hfix x)
    have hall : ∀ x : QE (E := E) v, ∃ c, algebraMap (𝓞 F ⧸ v.asIdeal) (QE (E := E) v) c = x := by
      by_cases h2 : (2 : QE (E := E) v) = 0
      · haveI : Module.Finite (𝓞 F ⧸ v.asIdeal) (QE (E := E) v) :=
          Module.finite_of_finrank_pos (by rw [hr]; norm_num)
        haveI : Finite (QE (E := E) v) := Module.finite_of_finite (𝓞 F ⧸ v.asIdeal)
        have hinjsq : Function.Injective (fun y : QE (E := E) v => y * y) := by
          intro a b hab
          have hab' : a * a = b * b := hab
          have h3 : (a - b) * (a - b) = 0 := by
            have e1 : (a - b) * (a - b) = a * a - b * b - 2 * b * (a - b) := by ring
            rw [e1, hab', h2]
            ring
          exact sub_eq_zero.mp (mul_self_eq_zero.mp h3)
        intro x
        obtain ⟨y, hy⟩ := Finite.injective_iff_surjective.mp hinjsq x
        obtain ⟨c, hc⟩ := hsq y
        exact ⟨c, hc.trans hy⟩
      · intro x
        obtain ⟨c0, hc0⟩ := hsq x
        obtain ⟨c1, hc1⟩ := hsq (x + 1)
        refine ⟨(c1 - c0 - 1) * 2⁻¹, ?_⟩
        have hx2 : algebraMap (𝓞 F ⧸ v.asIdeal) (QE (E := E) v) (c1 - c0 - 1) = 2 * x := by
          rw [map_sub, map_sub, map_one, hc0, hc1]
          ring
        rw [map_mul, map_inv₀, hx2, map_ofNat, mul_comm]
        exact inv_mul_cancel_left₀ h2 x
    have hle1 : Module.finrank (𝓞 F ⧸ v.asIdeal) (QE (E := E) v) ≤ 1 :=
      finrank_le_one (1 : QE (E := E) v) (fun w => by
        obtain ⟨c, hc⟩ := hall w
        exact ⟨c, by rw [← Algebra.algebraMap_eq_smul_one, hc]⟩)
    omega
  · right
    refine ⟨hlink.mpr hp, ?_⟩
    obtain ⟨e, he⟩ := qSplit_holds σ J ψ v hS hU hp
    refine ⟨(e : QE (E := E) v →+* _).comp ρ, ?_, ?_, ?_⟩
    · exact e.surjective.comp hρ.1
    · intro x
      rw [← hρ.2.1 x]
      show e (ρ x) = 0 ↔ ρ x = 0
      exact map_eq_zero_iff _ e.injective
    · intro x y hxy
      show e (ρ y) = RingEquiv.prodComm (e (ρ x))
      rw [hρ.2.2 x y hxy, he]
      rfl
end PI.OmLocU.Red
