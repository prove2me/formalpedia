-- Prove2me | solution 1 for GlobalTheory.Branching.RankTwo.comps_bijective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T23:10:51.409537+00:00
-- url     : https://prove2.me/submissions/bf20e49e-3ae3-423e-b131-d6aca5d775db

import Mathlib
import Definitions.hex_f4.hex_71.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_FiniteIntertwining
import Definitions.hex_98.hex_b4.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_BranchingRankTwo
import Theorems.hex_8c.hex_78.Thm_GlobalTheory_Branching_RankTwo_big_supp
import Theorems.hex_e4.hex_04.Thm_GlobalTheory_Branching_RankTwo_mono_mem
import Theorems.hex_a7.hex_1a.Thm_GlobalTheory_Branching_RankTwo_eq_smul_one
import Theorems.hex_f9.hex_6e.Thm_GlobalTheory_Branching_RankTwo_interlace_iff
import Theorems.hex_f1.hex_52.Thm_GlobalTheory_Branching_RankTwo_below_ext
import Theorems.hex_63.hex_49.Thm_GlobalTheory_Branching_RankTwo_comps_apply
import Theorems.hex_29.hex_62.Thm_GlobalTheory_Branching_RankTwo_one_ne
import Theorems.hex_c3.hex_77.Thm_Formalism_FrobeniusOrbits_Principal_one_ne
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
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on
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
theorem _root_.solution (lam : DomWeight 2) [Fintype (Below h12 lam)] [DecidableEq (Below h12 lam)] :
    Function.Bijective (comps lam) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro f hf
    apply Subtype.ext
    ext m
    by_contra hm
    obtain ⟨h2, h3, h4⟩ := big_supp lam f m hm
    push_cast at h2
    let mu : Below h12 lam := ⟨⟨fun _ => lam.w 1 + m (0, 0), fun _ _ _ => le_rfl⟩, by
      rw [interlace_iff]; simp only; omega⟩
    have e : expo lam mu.1 = m := by
      ext ⟨i, j⟩
      fin_cases i <;> fin_cases j <;> simp [expo, mu] <;> omega
    have := comps_apply lam f mu
    rw [hf, e] at this
    exact hm ((smul_eq_zero.1 this.symm).resolve_right (one_ne _))
  · intro x
    induction x using DirectSum.induction_on with
    | zero => exact ⟨0, map_zero _⟩
    | add x y hx hy =>
      obtain ⟨f, rfl⟩ := hx
      obtain ⟨g, rfl⟩ := hy
      exact ⟨f + g, map_add _ _ _⟩
    | of mu x =>
      have hi := (interlace_iff _ _).1 mu.2
      have hmono : (X (0, 0) ^ (mu.1.w 0 - lam.w 1).toNat * X (1, 0) ^ (lam.w 0 - mu.1.w 0).toNat :
          MvPolynomial (Fin 2 × Fin 2) ℂ) = monomial (expo lam mu.1) 1 := by
        simp [expo, X_pow_eq_monomial, monomial_mul]
      let v : nablaSq ℂ 2 lam := ⟨_, mono_mem lam (mu.1.w 0 - lam.w 1).toNat (lam.w 0 - mu.1.w 0).toNat
        (by push_cast; omega)⟩
      refine ⟨coeff 0 x.1 • v, ?_⟩
      ext1 nu
      rw [comps_apply, Submodule.coe_smul, coeff_smul]
      simp only [v, hmono, coeff_monomial]
      by_cases h : nu = mu
      · subst h
        rw [DirectSum.of_eq_same, if_pos rfl, smul_eq_mul, mul_one, ← eq_smul_one]
      · rw [DirectSum.of_eq_of_ne _ _ _ h, if_neg, smul_zero, zero_smul]
        intro e
        apply h
        have hj := (interlace_iff _ _).1 nu.2
        have := congrArg (fun m : Fin 2 × Fin 2 →₀ ℕ => m (0, 0)) e
        simp [expo] at this
        exact below_ext (by omega)
end GlobalTheory.Branching.RankTwo
