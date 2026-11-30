-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Num.QuotModel.trivFlagMod_euler
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T09:08:21.662129+00:00
-- url     : https://prove2.me/submissions/6ad7acb6-4dde-444a-8d3c-fd223b7af552

import Mathlib
import Definitions.hex_d0.hex_18.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TrivFlagMod
import Definitions.hex_38.hex_f6.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsLatFamilyLineFamZero
import Theorems.hex_86.hex_aa.Thm_GlobalTheory_CompanionTheory_Ar_Num_QuotModel_mseg_pt
import Theorems.hex_b9.hex_ad.Thm_GlobalTheory_CompanionTheory_Ar_Num_QuotModel_chartMon_pt
import Theorems.hex_39.hex_86.Thm_GlobalTheory_CompanionTheory_Ar_Num_QuotModel_t_mem
import Theorems.hex_b0.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_Num_QuotModel_tinv_mem
import Theorems.hex_a8.hex_1b.Thm_GlobalTheory_CompanionTheory_Ar_Num_QuotModel_chart_cases

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.QuotModel
open ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles GlobalTheory.CompanionTheory.Ar.Num
variable {o : Type*} [CommRing o] {Ω : Type*} [Field Ω] [Algebra o Ω]
namespace GlobalTheory.CompanionTheory.Ar.Num.QuotModel
theorem _root_.solution (ϖ : o) {t : Ω} (ht : t ≠ 0) :
    TrivFlagMod o ϖ (pt t) 2 ![fun _ => -1, fun _ => 1] := by
  have h0 := t_mem (o := o) t
  have h1 := tinv_mem (o := o) t
  refine ⟨fun s => ![!![1, 0; t, 1], !![t⁻¹, -1; 1, 0]] (s ()), fun s _ => ?_, fun s r _ _ => ?_⟩
  · rcases chart_cases s with rfl | rfl
    · refine ⟨fun i j => ?_, 1, one_mem _, 0, zero_mem _, by simp⟩
      fin_cases i <;> fin_cases j <;> simp [h0]
    · refine ⟨fun i j => ?_, 1, one_mem _, 0, zero_mem _, by simp⟩
      fin_cases i <;> fin_cases j <;> simp [h1]
  · rcases chart_cases s with rfl | rfl <;> rcases chart_cases r with rfl | rfl
    · refine ⟨0, 1, 0, fun i j => ?_, fun i j => ?_, fun i j h => ?_, fun i => ?_, fun i j => ?_, by simp⟩
      · fin_cases i <;> fin_cases j <;> simp
      · simp
      · exact Matrix.one_apply_ne h.ne'
      · simp [chartMon_pt]
      · fin_cases i <;> fin_cases j <;> simp [h0]
    · refine ⟨1, !![1, t⁻¹; 0, t⁻¹ * t⁻¹], 0, fun i j => ?_, fun i j => ?_, fun i j h => ?_,
        fun i => ?_, fun i j => ?_, ?_⟩
      · fin_cases i <;> fin_cases j <;> simp [h1, mul_mem, -mul_inv_rev]
      · simp
      · fin_cases i <;> fin_cases j <;> simp_all
      · fin_cases i <;> simp [chartMon_pt, mseg_pt, ht]
      · fin_cases i <;> fin_cases j <;> simp [mseg_pt, h1, ht]
      · ext i j
        fin_cases i <;> fin_cases j <;> simp [mseg_pt, ht, Matrix.mul_apply, Fin.sum_univ_two]
    · refine ⟨1, !![1, -t; 0, t * t], 0, fun i j => ?_, fun i j => ?_, fun i j h => ?_,
        fun i => ?_, fun i j => ?_, ?_⟩
      · fin_cases i <;> fin_cases j <;> simp [h0, mul_mem]
      · simp
      · fin_cases i <;> fin_cases j <;> simp_all
      · fin_cases i <;> simp [chartMon_pt, mseg_pt, ht]
      · fin_cases i <;> fin_cases j <;> simp [mseg_pt, h0, ht]
      · ext i j
        fin_cases i <;> fin_cases j <;> simp [mseg_pt, ht, Matrix.mul_apply, Fin.sum_univ_two]
    · refine ⟨0, 1, 0, fun i j => ?_, fun i j => ?_, fun i j h => ?_, fun i => ?_, fun i j => ?_, by simp⟩
      · fin_cases i <;> fin_cases j <;> simp
      · simp
      · exact Matrix.one_apply_ne h.ne'
      · fin_cases i <;> simp [chartMon_pt, ht]
      · fin_cases i <;> fin_cases j <;> simp [h1]
end GlobalTheory.CompanionTheory.Ar.Num.QuotModel
