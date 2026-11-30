-- Prove2me | solution 1 for GlobalTheory.SnMass.VolN.IntG.mem_dInv_two_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T14:36:08.106415+00:00
-- url     : https://prove2.me/submissions/449b0bfa-f80f-4538-a981-9fedc1430c57

import Mathlib
import Definitions.hex_68.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsVolData
import Definitions.hex_7c.hex_4f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_PadicValNatAbsNormEqZero
import Definitions.hex_32.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IntegralUnipotentAntidiagonalMemSkewLattice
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


section
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgAlg GlobalTheory.SgGlob GlobalTheory.SnMass GlobalTheory.SnMass.VolN
open scoped TensorProduct ENNReal nonZeroDivisors Pointwise
namespace GlobalTheory.SnMass.VolN.IntG
section Field
variable {E : Type} [Field E] [NumberField E]
open NumberField IsDedekindDomain MeasureTheory Matrix in
open scoped TensorProduct ENNReal nonZeroDivisors Pointwise in
variable {E : Type} [Field E] [NumberField E] in
private lemma algEquiv_map_mem_one_fractionalIdeal {E : Type} [Field E] [NumberField E] (t : E ≃ₐ[ℚ] E) {x : E}
    (hx : x ∈ (1 : FractionalIdeal (𝓞 E)⁰ E)) : t x ∈ (1 : FractionalIdeal (𝓞 E)⁰ E) := by
  obtain ⟨y, rfl⟩ := (FractionalIdeal.mem_one_iff _).1 hx
  have hint : IsIntegral ℤ (t (algebraMap (𝓞 E) E y)) :=
    (y.isIntegral_coe).map (t.toAlgHom.restrictScalars ℤ)
  exact (FractionalIdeal.mem_one_iff _).2 ⟨⟨_, hint⟩, rfl⟩
open NumberField IsDedekindDomain MeasureTheory Matrix in
open scoped TensorProduct ENNReal nonZeroDivisors Pointwise in
variable {E : Type} [Field E] [NumberField E] in
private lemma trace_map_mul_eq_trace_mul_map_of_involutive {E : Type} [Field E] [NumberField E] (t : E ≃ₐ[ℚ] E)
    (ht : ∀ x, t (t x) = x) (y a : E) :
    Algebra.trace ℚ E (t y * a) = Algebra.trace ℚ E (y * t a) := by
  have h : t y * a = t (y * t a) := by rw [map_mul, ht]
  rw [h, Algebra.trace_eq_of_algEquiv]
open NumberField IsDedekindDomain MeasureTheory Matrix in
open scoped TensorProduct ENNReal nonZeroDivisors Pointwise in
variable {E : Type} [Field E] [NumberField E] in
private lemma map_mem_dual_one_of_involutive {E : Type} [Field E] [NumberField E] (t : E ≃ₐ[ℚ] E)
    (ht : ∀ x, t (t x) = x) {y : E}
    (hy : y ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 E)⁰ E)) :
    t y ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 E)⁰ E) := by
  have h1 : (1 : FractionalIdeal (𝓞 E)⁰ E) ≠ 0 := Ne.symm (zero_ne_one' _)
  rw [FractionalIdeal.mem_dual h1] at hy ⊢
  intro a ha
  have := hy (t a) (algEquiv_map_mem_one_fractionalIdeal t ha)
  simpa [Algebra.traceForm_apply, trace_map_mul_eq_trace_mul_map_of_involutive t ht] using this
open NumberField IsDedekindDomain MeasureTheory Matrix in
open scoped TensorProduct ENNReal nonZeroDivisors Pointwise in
variable {E : Type} [Field E] [NumberField E] in
private lemma map_mem_differentIdeal_of_involutive {E : Type} [Field E] [NumberField E] (t : E ≃ₐ[ℚ] E)
    (ht : ∀ x, t (t x) = x) {x : E}
    (hx : x ∈ ((differentIdeal ℤ (𝓞 E) : FractionalIdeal (𝓞 E)⁰ E))) :
    t x ∈ ((differentIdeal ℤ (𝓞 E) : FractionalIdeal (𝓞 E)⁰ E)) := by
  rw [coeIdeal_differentIdeal ℤ ℚ] at hx ⊢
  have h0 : FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 E)⁰ E) ≠ 0 :=
    FractionalIdeal.dual_ne_zero ℤ ℚ (Ne.symm (zero_ne_one' (FractionalIdeal (𝓞 E)⁰ E)))
  rw [FractionalIdeal.mem_inv_iff h0] at hx ⊢
  intro y hy
  have h1 := algEquiv_map_mem_one_fractionalIdeal t (hx (t y) (map_mem_dual_one_of_involutive t ht hy))
  rwa [map_mul, ht] at h1
open NumberField IsDedekindDomain MeasureTheory Matrix in
open scoped TensorProduct ENNReal nonZeroDivisors Pointwise in
variable {E : Type} [Field E] [NumberField E] in
private lemma map_mem_differentIdeal_pow_of_involutive {E : Type} [Field E] [NumberField E] (t : E ≃ₐ[ℚ] E)
    (ht : ∀ x, t (t x) = x) (m : ℕ) {x : E}
    (hx : x ∈ ((differentIdeal ℤ (𝓞 E) : FractionalIdeal (𝓞 E)⁰ E)) ^ m) :
    t x ∈ ((differentIdeal ℤ (𝓞 E) : FractionalIdeal (𝓞 E)⁰ E)) ^ m := by
  induction m generalizing x with
  | zero => rw [pow_zero] at hx ⊢; exact algEquiv_map_mem_one_fractionalIdeal t hx
  | succ n ih =>
    rw [pow_succ] at hx ⊢
    refine FractionalIdeal.mul_induction_on (C := fun z => t z ∈ _) hx ?_ ?_
    · intro i hi j hj
      rw [map_mul]
      exact FractionalIdeal.mul_mem_mul (ih hi) (map_mem_differentIdeal_of_involutive t ht hj)
    · intro a b ha hb
      rw [map_add]
      exact Submodule.add_mem _ ha hb
end Field
section Place
variable {E : Type} [Field E]
end Place
end GlobalTheory.SnMass.VolN.IntG
end
end

set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgAlg GlobalTheory.SgGlob GlobalTheory.SnMass GlobalTheory.SnMass.VolN
open scoped TensorProduct ENNReal nonZeroDivisors Pointwise
open GlobalTheory GlobalTheory.SnMass GlobalTheory.SnMass.VolN GlobalTheory.SnMass.VolN.IntG
variable {E : Type} [Field E] [NumberField E]
open NumberField IsDedekindDomain MeasureTheory Matrix
open scoped TensorProduct ENNReal nonZeroDivisors Pointwise
variable {E : Type} [Field E] [NumberField E]
namespace GlobalTheory.SnMass.VolN.IntG
namespace _root_.GlobalTheory.SnMass.VolN.IntG
theorem _root_.solution (t : E ≃ₐ[ℚ] E) (ht : ∀ x, t (t x) = x) (m : ℕ) (c : E)
    (h : ∀ x ∈ ((differentIdeal ℤ (𝓞 E) : FractionalIdeal (𝓞 E)⁰ E)) ^ m,
      ∀ y ∈ ((differentIdeal ℤ (𝓞 E) : FractionalIdeal (𝓞 E)⁰ E)) ^ m,
      x * t y * c ∈ (algebraMap (𝓞 E) E).range) :
    c ∈ _root_.GlobalTheory.SgGlob.dInv E (2 * m) := by
  unfold _root_.GlobalTheory.SgGlob.dInv
  have hD : ((differentIdeal ℤ (𝓞 E) : FractionalIdeal (𝓞 E)⁰ E)) ≠ 0 := by
    rw [ne_eq, FractionalIdeal.coeIdeal_eq_zero]
    exact differentIdeal_ne_bot
  rw [inv_pow, two_mul, pow_add, FractionalIdeal.mem_inv_iff (mul_ne_zero (pow_ne_zero _ hD) (pow_ne_zero _ hD))]
  intro z hz
  refine FractionalIdeal.mul_induction_on (C := fun w => c * w ∈ (1 : FractionalIdeal (𝓞 E)⁰ E)) hz ?_ ?_
  · intro i hi j hj
    obtain ⟨u, hu⟩ := h i hi (t j) (map_mem_differentIdeal_pow_of_involutive t ht m hj)
    refine (FractionalIdeal.mem_one_iff _).2 ⟨u, ?_⟩
    rw [hu, ht]; ring
  · intro a b ha hb
    rw [mul_add]
    exact Submodule.add_mem _ ha hb
end _root_.GlobalTheory.SnMass.VolN.IntG
end GlobalTheory.SnMass.VolN.IntG
