-- Prove2me | solution 1 for GlobalTheory.PDivGroup.smul_muTate_bijective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T05:09:19.198088+00:00
-- url     : https://prove2.me/submissions/762d4a12-a65a-4d80-88a7-f1e16da30dba

import Mathlib
import Definitions.hex_d3.hex_b8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToSpanSingletonConstGenInjective
import Definitions.hex_14.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsCounitEqOneMulEqZeroOfIsNilpotent
import Definitions.hex_91.hex_11.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueAlgEquivOfCompatibleQuotient
import Definitions.hex_dd.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConvEqOneOfForallPairing
import Theorems.hex_a8.hex_12.Thm_GlobalTheory_TateFree_surjective_of_mod
import Theorems.hex_06.hex_d7.Thm_GlobalTheory_PDivGroup_TateOver_eq_zero_of_forall_pow_smul
import Theorems.hex_db.hex_61.Thm_GlobalTheory_PDivGroup_tateLevel_apply
import Theorems.hex_3a.hex_f7.Thm_GlobalTheory_PDivGroup_muRoot_eq_one_iff
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_10.hex_1d.Thm_GlobalTheory_PDiv_cast_digit
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
import Theorems.hex_1e.hex_55.Thm_GlobalTheory_PDiv_pow_digit_natCast
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AugCot.baseChangeAug_tmul
attribute [local simp] GlobalTheory.AugCot.baseChangeEquiv_tmul_d
attribute [local simp] GlobalTheory.AugCot.mvPolynomialBasis_apply
attribute [local simp] GlobalTheory.PDiv.digit_zero
attribute [local simp] GlobalTheory.PDiv.muChar_muT
attribute [local simp] GlobalTheory.PDivGroup.muLieGen_dlogT


attribute [local simp] GlobalTheory.PDivGroup.tateLevel_apply

set_option autoImplicit false
noncomputable section
open TensorProduct Coalgebra Bialgebra WithConv Module
open GlobalTheory
open GlobalTheory.PDivGroup
open PDiv TateFree
variable {p : ℕ} {O : Type} [CommRing O] (G : PDivGroup p O)
variable {B : Type} [CommRing B] [Algebra O B]
variable [Fact p.Prime] {G}
namespace GlobalTheory.PDivGroup
theorem _root_.solution [IsDomain B] (ζ : ℕ → B) (h0 : ζ 0 = 1)
    (h : ∀ n, ζ (n + 1) ^ p = ζ n) (hζ : ∀ n, IsPrimitiveRoot (ζ n) (p ^ n)) :
    Function.Bijective fun a : ℤ_[p] => a • muTate O ζ h0 h := by
  change Function.Bijective (LinearMap.toSpanSingleton ℤ_[p] _ (muTate O ζ h0 h))
  constructor
  · rw [injective_iff_map_eq_zero]
    intro a ha
    refine PadicInt.ext_of_toZModPow.1 fun n => ?_
    have h1 := congrArg (muRoot · n) ha
    simp only [LinearMap.toSpanSingleton_apply, muRoot_smul, muRoot_muTate, muRoot_zero] at h1
    rw [← cast_digit, map_zero, ZMod.natCast_eq_zero_iff]
    exact ((hζ n).pow_eq_one_iff_dvd _).1 h1
  · refine surjective_of_mod _ TateOver.eq_zero_of_forall_pow_smul fun y => ?_
    obtain ⟨k, -, hk⟩ := (hζ 1).eq_pow_of_pow_eq_one (muRoot_pow_self y 1)
    have h1 : muRoot ((k : ℤ_[p]) • muTate O ζ h0 h) 1 = muRoot y 1 := by
      rw [muRoot_smul, pow_digit_natCast (muRoot_pow_self _ 1), muRoot_muTate, hk]
    obtain ⟨z, hz⟩ := (muRoot_eq_one_iff (y - (k : ℤ_[p]) • muTate O ζ h0 h) 1).1 <| by
      have h2 := muRoot_add (y - (k : ℤ_[p]) • muTate O ζ h0 h) ((k : ℤ_[p]) • muTate O ζ h0 h) 1
      rw [sub_add_cancel, h1] at h2
      have h3 : muRoot y 1 ≠ 0 := (IsUnit.of_pow_eq_one (muRoot_pow_self y 1)
        (NeZero.ne _)).ne_zero
      exact mul_right_cancel₀ h3 (h2.symm.trans (one_mul _).symm)
    exact ⟨k, z, by rwa [pow_one] at hz⟩
end GlobalTheory.PDivGroup
