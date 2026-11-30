-- Prove2me | solution 1 for GlobalTheory.FieldSize.natCast_mem_differentIdeal_of_root
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T13:49:20.067321+00:00
-- url     : https://prove2.me/submissions/689985bb-25bc-4011-8c76-2931f4a4a8b7

import Mathlib
import Definitions.hex_83.hex_74.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_FiniteDimensionalOfSz
import Definitions.hex_73.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_LogRootDiscrLeOfNatCastMemDifferentIdeal
import Definitions.hex_ea.hex_66.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_FieldSizeAdjoinKthRoot
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_a4.hex_c4.Thm_Reformulated_AutPerF_AinfInv_algebraMap_injective
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_81.hex_85.Thm_Reformulated_AutPerF_BcrisPlus_algebraMap_injective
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
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.FieldSize Polynomial
open scoped IntermediateField nonZeroDivisors
namespace GlobalTheory.FieldSize
set_option autoImplicit false in
open NumberField IsDedekindDomain Polynomial in
open scoped IntermediateField nonZeroDivisors in
private theorem natCast_mul_pow_pred_mem_differentIdeal_of_pow_eq {K L : Type} [Field K]
    [NumberField K] [Field L] [NumberField L] [Algebra K L] (k : ℕ) (β : 𝓞 L) (r : 𝓞 K)
    (hβ : β ^ k = algebraMap (𝓞 K) (𝓞 L) r)
    (hgen : Algebra.adjoin K {algebraMap (𝓞 L) L β} = ⊤) :
    (k : 𝓞 L) * β ^ (k - 1) ∈ differentIdeal (𝓞 K) (𝓞 L) := by
  have hint : IsIntegral (𝓞 K) β := Algebra.IsIntegral.isIntegral β
  obtain ⟨h, hh⟩ := minpoly.isIntegrallyClosed_dvd hint (p := X ^ k - C r) (by simp [hβ])
  have hmem := aeval_derivative_mem_differentIdeal (𝓞 K) K L β hgen
  have hder : aeval β (derivative (X ^ k - C r : (𝓞 K)[X])) = (k : 𝓞 L) * β ^ (k - 1) := by
    simp [derivative_X_pow]
  rw [← hder, hh, derivative_mul, map_add, map_mul, map_mul, minpoly.aeval, zero_mul, add_zero]
  exact Ideal.mul_mem_right _ _ hmem
end GlobalTheory.FieldSize
end

set_option autoImplicit false
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.FieldSize Polynomial
open scoped IntermediateField nonZeroDivisors
open GlobalTheory GlobalTheory.FieldSize
set_option autoImplicit false
open NumberField IsDedekindDomain Polynomial
open scoped IntermediateField nonZeroDivisors
namespace GlobalTheory.FieldSize
namespace _root_.GlobalTheory.FieldSize
theorem _root_.solution {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] (k : ℕ) (hk : 0 < k) (y : K) (hy : y ≠ 0) (I : Submodule (𝓞 K) K)
    (hI : I ^ k = Submodule.span (𝓞 K) {y}) (z : L) (hz : z ^ k = algebraMap K L y)
    (hL : Algebra.adjoin K {z} = ⊤) : (k : 𝓞 L) ∈ differentIdeal (𝓞 K) (𝓞 L) := by
  classical
  have hy' : algebraMap K L y ≠ 0 := (_root_.map_ne_zero _).mpr hy
  have hz0 : z ≠ 0 := by
    rintro rfl
    rw [zero_pow hk.ne'] at hz
    exact hy' hz.symm
  have hzk : z ^ k ≠ 0 := pow_ne_zero k hz0
  have htop : K⟮z⟯ = ⊤ := by
    rw [← IntermediateField.toSubalgebra_inj, IntermediateField.top_toSubalgebra, eq_top_iff, ← hL]
    exact IntermediateField.algebra_adjoin_le_adjoin K {z}
  have hpow : ∀ b ∈ I, ∃ r : 𝓞 K, b ^ k = algebraMap (𝓞 K) K r * y := by
    intro b hb
    have hbk : b ^ k ∈ Submodule.span (𝓞 K) {y} := by
      rw [← hI]
      exact Submodule.pow_mem_pow I hb k
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hbk
    exact ⟨r, by rw [← hr, Algebra.smul_def]⟩
  have hquot : ∀ b ∈ I, ∃ β : 𝓞 L, algebraMap (𝓞 L) L β * z = algebraMap K L b := by
    intro b hb
    obtain ⟨r, hr⟩ := hpow b hb
    have hint : IsIntegral ℤ (algebraMap K L b / z) := by
      refine IsIntegral.of_pow hk ?_
      have hq : (algebraMap K L b / z) ^ k = algebraMap K L (algebraMap (𝓞 K) K r) := by
        rw [div_pow, ← map_pow, hr, map_mul, hz, mul_div_cancel_right₀ _ hy']
      rw [hq]
      exact (RingOfIntegers.isIntegral_coe r).algebraMap
    exact ⟨⟨_, hint⟩, div_mul_cancel₀ _ hz0⟩
  set S : Set (𝓞 L) :=
    {β | ∃ b ∈ I, b ≠ 0 ∧ algebraMap (𝓞 L) L β * z = algebraMap K L b} with hS
  have hmemS : ∀ β ∈ S, (k : 𝓞 L) * β ^ (k - 1) ∈ differentIdeal (𝓞 K) (𝓞 L) := by
    rintro β ⟨b, hb, hb0, hβb⟩
    obtain ⟨r, hr⟩ := hpow b hb
    have hβ0 : algebraMap (𝓞 L) L β ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hβb
      exact hb0 ((map_eq_zero _).mp hβb.symm)
    refine natCast_mul_pow_pred_mem_differentIdeal_of_pow_eq k β r ?_ ?_
    · apply FaithfulSMul.algebraMap_injective (𝓞 L) L
      rw [map_pow, ← IsScalarTower.algebraMap_apply (𝓞 K) (𝓞 L) L,
        IsScalarTower.algebraMap_apply (𝓞 K) K L]
      refine mul_right_cancel₀ hzk ?_
      rw [← mul_pow, hβb, ← map_pow, hr, map_mul, hz]
    · have hK : K⟮algebraMap (𝓞 L) L β⟯ = ⊤ := by
        rw [eq_top_iff, ← htop, IntermediateField.adjoin_simple_le_iff]
        have hzeq : z = algebraMap K L b / algebraMap (𝓞 L) L β := by
          rw [← hβb, mul_div_cancel_left₀ _ hβ0]
        rw [hzeq]
        exact div_mem (IntermediateField.algebraMap_mem _ b)
          (IntermediateField.mem_adjoin_simple_self K _)
      rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
        (Algebra.IsAlgebraic.isAlgebraic _), hK, IntermediateField.top_toSubalgebra]
  have key : ∀ n : ℕ, ∀ w ∈ I ^ n, ∃ t ∈ Ideal.span S ^ n,
      algebraMap (𝓞 L) L t * z ^ n = algebraMap K L w := by
    intro n
    induction n with
    | zero =>
      intro w hw
      rw [pow_zero, Submodule.mem_one] at hw
      obtain ⟨r, rfl⟩ := hw
      refine ⟨algebraMap (𝓞 K) (𝓞 L) r, by simp, ?_⟩
      rw [pow_zero, mul_one, ← IsScalarTower.algebraMap_apply (𝓞 K) (𝓞 L) L,
        ← IsScalarTower.algebraMap_apply (𝓞 K) K L]
    | succ n ih =>
      intro w hw
      rw [pow_succ] at hw
      refine Submodule.mul_induction_on (C := fun w => ∃ t ∈ Ideal.span S ^ (n + 1),
        algebraMap (𝓞 L) L t * z ^ (n + 1) = algebraMap K L w) hw ?_ ?_
      · intro a ha b hb
        obtain ⟨t, ht, hta⟩ := ih a ha
        by_cases hb0 : b = 0
        · exact ⟨0, zero_mem _, by simp [hb0]⟩
        obtain ⟨β, hβ⟩ := hquot b hb
        refine ⟨t * β, ?_, ?_⟩
        · rw [pow_succ]
          exact Ideal.mul_mem_mul ht (Ideal.subset_span ⟨b, hb, hb0, hβ⟩)
        · rw [map_mul, map_mul, pow_succ, ← hta, ← hβ]
          ring
      · rintro x x' ⟨t, ht, htx⟩ ⟨t', ht', htx'⟩
        exact ⟨t + t', add_mem ht ht', by rw [map_add, add_mul, htx, htx', map_add]⟩
  have hspan : Ideal.span S = ⊤ := by
    have hyk : y ∈ I ^ k := by
      rw [hI]
      exact Submodule.mem_span_singleton_self y
    obtain ⟨t, ht, htz⟩ := key k y hyk
    have ht1 : t = 1 := by
      apply FaithfulSMul.algebraMap_injective (𝓞 L) L
      rw [map_one]
      refine mul_right_cancel₀ hzk ?_
      rw [htz, hz, one_mul]
    rw [Ideal.eq_top_iff_one]
    exact Ideal.pow_le_self hk.ne' (by rw [← ht1]; exact ht)
  have h1 : (1 : 𝓞 L) ∈ Ideal.span ((fun x => x ^ (k - 1)) '' S) := by
    rw [Ideal.span_pow_eq_top S hspan]
    exact Submodule.mem_top
  have hfin := Submodule.span_induction
    (p := fun x _ => (k : 𝓞 L) * x ∈ differentIdeal (𝓞 K) (𝓞 L))
    (by rintro _ ⟨β, hβ, rfl⟩; exact hmemS β hβ) (by simp)
    (fun x x' _ _ hx hx' => by rw [mul_add]; exact add_mem hx hx')
    (fun a x _ hx => by rw [smul_eq_mul, mul_left_comm]; exact Ideal.mul_mem_left _ a hx) h1
  simpa using hfin
end _root_.GlobalTheory.FieldSize
end GlobalTheory.FieldSize
