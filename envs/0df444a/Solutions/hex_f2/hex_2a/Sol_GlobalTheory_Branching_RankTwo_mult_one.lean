-- Prove2me | solution 1 for GlobalTheory.Branching.RankTwo.mult_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T23:39:38.871042+00:00
-- url     : https://prove2.me/submissions/1254105a-8383-4383-aa85-083d806484d7

import Mathlib
import Definitions.hex_f4.hex_71.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_FiniteIntertwining
import Definitions.hex_98.hex_b4.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_BranchingRankTwo
import Theorems.hex_99.hex_ce.Thm_GlobalTheory_Branching_RankTwo_coeff_res
import Theorems.hex_a8.hex_60.Thm_GlobalTheory_Branching_RankTwo_small_act
import Theorems.hex_8c.hex_78.Thm_GlobalTheory_Branching_RankTwo_big_supp
import Theorems.hex_e4.hex_04.Thm_GlobalTheory_Branching_RankTwo_mono_mem
import Theorems.hex_a7.hex_1a.Thm_GlobalTheory_Branching_RankTwo_eq_smul_one
import Theorems.hex_34.hex_17.Thm_GlobalTheory_Branching_RankTwo_supp_image
import Theorems.hex_f9.hex_6e.Thm_GlobalTheory_Branching_RankTwo_interlace_iff
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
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
open MvPolynomial Formalism.BasicNotions
open Formalism.MainNotions.PrimeDegreeVariant (embGL Interlace)
open scoped DirectSum
noncomputable section
open GlobalTheory GlobalTheory.Branching GlobalTheory.Branching.RankTwo
variable {H : Type} [Group H] {ι : H →* GL (Fin 1) ℂ}
namespace GlobalTheory.Branching.RankTwo
theorem _root_.solution (hs : Separates ι) (lam : DomWeight 2) (mu : DomWeight 1) (hn : Interlace h12 lam mu) :
    mult ι h12 lam mu = 1 := by
  rw [interlace_iff] at hn
  obtain ⟨a, ha⟩ : ∃ a : ℕ, mu.w 0 = lam.w 1 + a := ⟨(mu.w 0 - lam.w 1).toNat, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b : ℕ, lam.w 0 = mu.w 0 + b := ⟨(lam.w 0 - mu.w 0).toNat, by omega⟩
  let m0 : Fin 2 × Fin 2 →₀ ℕ := Finsupp.single (0, 0) a + Finsupp.single (1, 0) b
  have hmono : (X (0, 0) ^ a * X (1, 0) ^ b : MvPolynomial (Fin 2 × Fin 2) ℂ) = monomial m0 1 := by
    simp [m0, X_pow_eq_monomial, monomial_mul]
  let v : nablaSq ℂ 2 lam := ⟨_, mono_mem lam a b (by push_cast; omega)⟩
  have hv : ∀ m, coeff m v.1 = if m0 = m then 1 else 0 := fun m => by
    simp only [v, hmono, coeff_monomial]
  let L : nablaSq ℂ 1 mu →ₗ[ℂ] nablaSq ℂ 2 lam :=
    LinearMap.smulRight ((lcoeff ℂ 0).comp (nablaSq ℂ 1 mu).subtype) v
  have hL : ∀ f, L f = coeff 0 f.1 • v := fun _ => rfl
  have hvy : ∀ y, resRep ι h12 lam y v = (ι y 0 0) ^ mu.w 0 • v := fun y => by
    apply Subtype.ext
    ext m
    have e3 : coeff m (resRep ι h12 lam y v).1 = _ := coeff_res lam (ι y) v.1 m
    rw [e3, Submodule.coe_smul, coeff_smul, hv, smul_eq_mul]
    split_ifs with h
    · subst h
      simp [m0, ha]
    · simp
  let T0 : (smallRep ι mu).IntertwiningMap (resRep ι h12 lam) := L.intertwiningMap_of_isIntertwiningMap _ _
    fun y f => by
      have e1 : smallRep ι mu y f = (ι y 0 0) ^ mu.w 0 • f := small_act mu (ι y) _
      rw [e1, map_smul, hL, map_smul, hvy, smul_comm]
  have hT0 : T0 (one' mu) = v := by
    show L _ = v
    simp [hL, one']
  refine (finrank_eq_one_iff_of_nonzero' T0 ?_).2 fun T => ⟨coeff m0 (T (one' mu)).1, ?_⟩
  · intro h
    have h1 : v = 0 := by rw [← hT0, h]; rfl
    have := hv m0
    rw [h1] at this
    simp at this
  · have key : T (one' mu) = coeff m0 (T (one' mu)).1 • v := by
      apply Subtype.ext
      ext m
      rw [Submodule.coe_smul, coeff_smul, hv, smul_eq_mul]
      split_ifs with h
      · rw [h, mul_one]
      · rw [mul_zero]
        by_contra hm
        have h1 := supp_image hs lam mu T m hm
        obtain ⟨h2, h3, h4⟩ := big_supp lam _ m hm
        push_cast at h2
        apply h
        ext ⟨i, j⟩
        fin_cases i <;> fin_cases j <;> simp [m0] <;> omega
    ext1
    ext1 f
    show coeff m0 (T (one' mu)).1 • L f = T f
    conv_rhs => rw [eq_smul_one mu f, map_smul, key]
    rw [hL, smul_comm]
end GlobalTheory.Branching.RankTwo
