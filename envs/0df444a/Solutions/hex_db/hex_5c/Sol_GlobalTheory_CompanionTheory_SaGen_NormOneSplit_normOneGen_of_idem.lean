-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SaGen.NormOneSplit.normOneGen_of_idem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T00:17:10.192011+00:00
-- url     : https://prove2.me/submissions/0fee2e06-7bb0-44f2-ad4a-d2169464a369

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_2d.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousSingleV
import Definitions.hex_c5.hex_d9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormOneGeneratedOfSplitIdempotent
import Theorems.hex_59.hex_a0.Thm_GlobalTheory_CompanionTheory_SaGen_NormOneSplit_exists_good
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_62.hex_08.Thm_GroundTheory_Global_residueFieldEquiv_mk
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
attribute [local simp] GroundTheory.Global.residueFieldEquiv_mk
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
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField GlobalTheory.Published Sa2 GlobalTheory.CompanionTheory.SaGen
open scoped TensorProduct Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SaGen GlobalTheory.CompanionTheory.SaGen.NormOneSplit
variable {K R : Type} [Field K] [CharZero K] [CommRing R] [Nontrivial R] [Algebra K R]
namespace GlobalTheory.CompanionTheory.SaGen.NormOneSplit
theorem _root_.solution (c : R →+* R) (hK : ∀ a : K, c (algebraMap K R a) = algebraMap K R a)
    (e : R) (he : e * e = e) (hs : e + c e = 1) (hz : e * c e = 0)
    (hsp : ∀ r : R, ∃ a b : K, r = algebraMap K R a * e + algebraMap K R b * c e) :
    NormOneGen c := by
  set f := c e with hf
  have hff : f * f = f := by rw [hf, ← map_mul, he]
  have hcf : c f = e := by
    have h := congrArg c hs
    rw [map_add, map_one] at h
    have : c f = 1 - f := by rw [← h]; ring
    rw [this, ← hs]; ring
  have he0 : e ≠ 0 := by
    intro h
    have hf0 : f = 0 := by rw [hf, h, map_zero]
    rw [h, hf0, add_zero] at hs
    exact zero_ne_one hs
  have hinj : ∀ x : K, algebraMap K R x * e = 0 → x = 0 := by
    intro x hx
    by_contra hne
    apply he0
    calc e = algebraMap K R (x⁻¹ * x) * e := by rw [inv_mul_cancel₀ hne, map_one, one_mul]
      _ = algebraMap K R x⁻¹ * (algebraMap K R x * e) := by rw [map_mul]; ring
      _ = 0 := by rw [hx, mul_zero]
  have hunit : ∀ x y : K, x ≠ 0 → y ≠ 0 → IsUnit (algebraMap K R x * e + algebraMap K R y * f) := by
    intro x y hx hy
    refine IsUnit.of_mul_eq_one (algebraMap K R x⁻¹ * e + algebraMap K R y⁻¹ * f) ?_
    have h1 : algebraMap K R x * algebraMap K R x⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel₀ hx, map_one]
    have h2 : algebraMap K R y * algebraMap K R y⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel₀ hy, map_one]
    calc _ = (algebraMap K R x * algebraMap K R x⁻¹) * (e * e)
          + (algebraMap K R y * algebraMap K R y⁻¹) * (f * f)
          + (algebraMap K R x * algebraMap K R y⁻¹ + algebraMap K R y * algebraMap K R x⁻¹) * (e * f) := by ring
      _ = 1 := by rw [h1, h2, he, hff, hz, mul_zero, add_zero, one_mul, one_mul]; exact hs
  intro α p hα hcα
  obtain ⟨a, b, hab⟩ := hsp α
  obtain ⟨p₁, p₂, hp⟩ := hsp p
  have hba : a = b := by
    have h := hcα
    rw [hab, map_add, map_mul, map_mul, hK, hK, hcf, ← hf] at h
    have h' := congrArg (fun t => t * e) h
    have : algebraMap K R (a - b) * e = 0 := by
      rw [map_sub]
      linear_combination (-1 : R) * h' + (algebraMap K R b - algebraMap K R a) * he
        + (algebraMap K R a - algebraMap K R b) * hz
    exact sub_eq_zero.1 (hinj _ this)
  subst hba
  have ha : a ≠ 0 := by
    rintro rfl
    have h0 : α * e = 0 := by
      rw [hab, map_zero, zero_mul, zero_mul, add_zero, zero_mul]
    exact he0 (hα.mul_right_eq_zero.1 h0)
  obtain ⟨m, hm, c1, c2, c3⟩ := exists_good a p₁ p₂ ha
  have hmm : algebraMap K R m * algebraMap K R m⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hm, map_one]
  have hμp : (algebraMap K R m * e + algebraMap K R m⁻¹ * f) * p =
      algebraMap K R (m * p₁) * e + algebraMap K R (m⁻¹ * p₂) * f := by
    rw [hp, map_mul, map_mul]
    linear_combination (algebraMap K R m * algebraMap K R p₁) * he +
      (algebraMap K R m⁻¹ * algebraMap K R p₂) * hff +
      (algebraMap K R m * algebraMap K R p₂ + algebraMap K R m⁻¹ * algebraMap K R p₁) * hz
  refine ⟨algebraMap K R m * e + algebraMap K R m⁻¹ * f, ?_, ?_, ?_⟩
  · simp only [map_add, map_mul, hK, hcf]
    rw [← hf]
    linear_combination (algebraMap K R m * algebraMap K R m⁻¹) * he +
      (algebraMap K R m * algebraMap K R m⁻¹) * hff +
      (algebraMap K R m ^ 2 + algebraMap K R m⁻¹ ^ 2) * hz + (e + f) * hmm + hs
  · rw [hμp, hab]
    have := hunit (a - m * p₁) (a - m⁻¹ * p₂) c1 c2
    convert this using 1
    simp only [map_sub]; ring
  · rw [hμp, hab]
    simp only [map_add, map_mul, hK, hcf]
    have := hunit (2 * a - m * p₁ - m⁻¹ * p₂) (2 * a - m * p₁ - m⁻¹ * p₂) c3 c3
    convert this using 1
    simp only [map_sub, map_mul, map_ofNat]; ring
end GlobalTheory.CompanionTheory.SaGen.NormOneSplit
