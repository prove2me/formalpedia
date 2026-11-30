-- Prove2me | solution 1 for GlobalTheory.PDA.Gen.E_props
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T08:55:58.050128+00:00
-- url     : https://prove2.me/submissions/6eeb56fe-b25f-4d48-97ae-dd4e9a68c453

import Mathlib
import Definitions.hex_f0.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RatBasisLinearIndependentInt
import Definitions.hex_d0.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsPreDividedPowersOfGenerators
import Theorems.hex_c5.hex_21.Thm_GlobalTheory_PDA_Gen_isExpType_one
import Theorems.hex_0f.hex_84.Thm_GlobalTheory_PDA_Gen_isExpType_mul
import Theorems.hex_5f.hex_46.Thm_GlobalTheory_PDA_Gen_isExpType_ser
import Theorems.hex_e3.hex_c8.Thm_P2M_GlobalTheory_PDA_Gen_coeff_zero_mul__d0f960517d6d
import Theorems.hex_f3.hex_02.Thm_P2M_GlobalTheory_PDA_Gen_coeff_one_mul__ea0c8e476006
import Theorems.hex_35.hex_66.Thm_GlobalTheory_PDA_Gen_coeff_mul_mem
import Theorems.hex_94.hex_14.Thm_GlobalTheory_PDA_Gen_L_add
import Theorems.hex_d0.hex_16.Thm_GlobalTheory_PDA_Gen_L_single
import Theorems.hex_a7.hex_38.Thm_GlobalTheory_PDA_Gen_L_zero
import Theorems.hex_16.hex_19.Thm_GlobalTheory_PDA_Gen_E_zero
import Theorems.hex_42.hex_a2.Thm_GlobalTheory_PDA_Gen_E_add
import Theorems.hex_b7.hex_38.Thm_GlobalTheory_PDA_Gen_E_single
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.Serre.mulChar_tmul



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open DividedPowers GlobalTheory.Cris GlobalTheory.PDA PowerSeries
open GlobalTheory GlobalTheory.PDA GlobalTheory.PDA.Gen
variable {B : Type} [CommRing B]
variable {ι : Type} (x : ι → B) (g : ι → ℕ → B)
variable {x g}
namespace GlobalTheory.PDA.Gen
theorem _root_.solution (h0 : ∀ i, g i 0 = 1) (h1 : ∀ i, g i 1 = x i)
    (hJ : ∀ i n, n ≠ 0 → g i n ∈ Ideal.span (Set.range x))
    (hm : ∀ i m n, g i m * g i n = ((m + n).choose m : B) * g i (m + n)) (c : ι →₀ B) :
    coeff 0 (E g c) = 1 ∧ coeff 1 (E g c) = L x c ∧
      (∀ n, n ≠ 0 → coeff n (E g c) ∈ Ideal.span (Set.range x)) ∧ IsExpType (E g c) := by
  induction c using Finsupp.induction with
  | zero =>
    rw [E_zero, L_zero]
    refine ⟨by simp, by simp [coeff_one], fun n hn ↦ by simp [coeff_one, hn], isExpType_one⟩
  | single_add i a f _ _ ih =>
    obtain ⟨ih0, ih1, ihJ, ihE⟩ := ih
    rw [E_add h0 hm, E_single h0, L_add, L_single]
    have s0 : coeff 0 (ser (g i) a) = 1 := by simp [ser, h0]
    have s1 : coeff 1 (ser (g i) a) = a * x i := by simp [ser, h1]
    refine ⟨by rw [coeff_zero_mul', s0, ih0, one_mul], by rw [coeff_one_mul', s0, s1, ih0, ih1]; ring,
      coeff_mul_mem (fun n hn ↦ by simp only [ser, coeff_mk]; exact Ideal.mul_mem_left _ _ (hJ i n hn)) ihJ,
      isExpType_mul (isExpType_ser (hm i) a) ihE⟩
end GlobalTheory.PDA.Gen
