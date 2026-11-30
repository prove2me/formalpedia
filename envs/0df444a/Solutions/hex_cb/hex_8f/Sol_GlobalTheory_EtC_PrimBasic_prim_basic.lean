-- Prove2me | solution 1 for GlobalTheory.EtC.PrimBasic.prim_basic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T20:00:26.715212+00:00
-- url     : https://prove2.me/submissions/adbcca89-1e9b-4259-8cd9-8cff5f515b5d

import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_bf.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimitiveRootPowUnitSubProdProperties
import Theorems.hex_d8.hex_7a.Thm_P2M_GlobalTheory_EtC_PrimBasic__c_prim_21642fd8fe18
import Theorems.hex_4b.hex_43.Thm_GlobalTheory_EtC_PrimBasic_aeval_cyc
import Theorems.hex_61.hex_2d.Thm_GlobalTheory_EtC_PrimBasic_transfer
import Theorems.hex_07.hex_22.Thm_GlobalTheory_EtC_PrimBasic_prim_pow_q
import Theorems.hex_77.hex_13.Thm_GlobalTheory_EtC_PrimBasic_prod_range
import Theorems.hex_0c.hex_41.Thm_GlobalTheory_EtC_PrimBasic_prod_coprime
import Theorems.hex_27.hex_70.Thm_GlobalTheory_EtC_PrimBasic_isUnit_pow_sub_pow_of_le
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6



set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
noncomputable section
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.PrimBasic
open Polynomial
namespace GlobalTheory.EtC.PrimBasic
theorem _root_.solution : ∀ (q : ℕ) [NeZero q] (A : Type) [CommRing A], (∀ ζ : Prim q A, ζ.1 ^ q = 1) ∧ (∀ (ζ : Prim q A) (a : ℕ), Nat.Coprime a q → ∃ ξ : Prim q A, ξ.1 = ζ.1 ^ a) ∧ (∀ (ζ : Prim q A) (a b : ℕ), ¬ a ≡ b [MOD q] → IsUnit (ζ.1 ^ a - ζ.1 ^ b)) ∧ (∀ (ζ : Prim q A) (x : A), x ^ q = 1 → ∏ a ∈ Finset.range q, (x - ζ.1 ^ a) = 0) ∧ (∀ (ζ ξ : Prim q A), ∏ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q), (ξ.1 - ζ.1 ^ a) = 0) ∧ ∀ (r : ℕ), r ∣ q → ∀ ζ : Prim q A, ∃ ξ : Prim r A, ξ.1 = ζ.1 ^ (q / r) := by
  intro q _ A _
  refine ⟨fun ζ => prim_pow_q ζ, ?_, ?_, ?_, ?_, ?_⟩
  · intro ζ a ha
    have h : aeval (ζ.1 ^ a) (cyclotomic q ℤ) = 0 := by
      rw [← aeval_X_pow (R := ℤ), ← aeval_comp]
      apply transfer ζ
      rw [aeval_comp, aeval_X_pow, aeval_cyc]
      exact ((μc_prim q).pow_of_coprime a ha).isRoot_cyclotomic (NeZero.pos q)
    exact ⟨(⟨ζ.1 ^ a, ζ.2.1, h⟩ : {z : A // IsUnit (q : A) ∧ aeval z (cyclotomic q ℤ) = 0}), rfl⟩
  · intro ζ a b hab
    rcases le_total b a with hle | hle
    · exact isUnit_pow_sub_pow_of_le ζ a b hab hle
    · have := isUnit_pow_sub_pow_of_le ζ b a (fun h => hab h.symm) hle
      have e : ζ.1 ^ a - ζ.1 ^ b = -(ζ.1 ^ b - ζ.1 ^ a) := by ring
      rw [e]; exact this.neg
  · intro ζ x hx
    have h := congrArg (eval x) (prod_range ζ)
    simpa [eval_prod, hx] using h
  · intro ζ ξ
    have h := congrArg (eval ξ.1) (prod_coprime ζ)
    rw [← aeval_cyc, ξ.2.2] at h
    simpa [eval_prod] using h
  · intro r hr ζ
    have hq0 : q ≠ 0 := NeZero.ne q
    have hr0 : r ≠ 0 := by rintro rfl; exact hq0 (Nat.eq_zero_of_zero_dvd hr)
    have hk0 : q / r ≠ 0 := (Nat.div_pos (Nat.le_of_dvd (NeZero.pos q) hr) (Nat.pos_of_ne_zero hr0)).ne'
    have hunit : IsUnit (r : A) := by
      obtain ⟨k, hk⟩ := hr
      have : IsUnit ((r : A) * k) := by rw [← Nat.cast_mul, ← hk]; exact ζ.2.1
      exact isUnit_of_mul_isUnit_left this
    have h : aeval (ζ.1 ^ (q / r)) (cyclotomic r ℤ) = 0 := by
      rw [← aeval_X_pow (R := ℤ), ← aeval_comp]
      apply transfer ζ
      rw [aeval_comp, aeval_X_pow, aeval_cyc]
      have hp := (μc_prim q).pow_of_dvd hk0 (Nat.div_dvd_of_dvd hr)
      rw [Nat.div_div_self hr hq0] at hp
      exact hp.isRoot_cyclotomic (Nat.pos_of_ne_zero hr0)
    exact ⟨(⟨ζ.1 ^ (q / r), hunit, h⟩ : {z : A // IsUnit (r : A) ∧ aeval z (cyclotomic r ℤ) = 0}), rfl⟩
end GlobalTheory.EtC.PrimBasic
