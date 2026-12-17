-- Prove2me | solution 1 for GlobalTheory.T.gram_isHermitian_l2_eq_double_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T12:43:49.366803+00:00
-- url     : https://prove2.me/submissions/164631c1-5408-4215-ae21-2bb57733a5b9

import Mathlib
import Definitions.hex_b5.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GramIsHermitianL2EqDoubleSum
import Definitions.hex_46.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRatioOfWeight
import Definitions.hex_6c.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GramIsHermitianL2EqDoubleSumStatement
import Theorems.hex_03.hex_2c.Thm_GlobalTheory_HSAmp_gram_isHermitian_and_l2_eq_quadratic_form
import Theorems.hex_57.hex_6b.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_gram


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology MeasureTheory GlobalTheory.HSAmp
open scoped ComplexOrder Matrix
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (S : Type) (Y : S → Type) [∀ σ, MeasurableSpace (Y σ)] (ι : Type) [Fintype ι] [DecidableEq ι] (μ : ∀ σ, Measure (Y σ)) (v : ∀ σ, Y σ → ι → ℂ), IsFam μ v → (gram μ v).IsHermitian ∧ ∀ c : ι → ℂ, (∀ σ, Integrable (cmb v c σ) (μ σ)) ∧ 0 ≤ l2 μ v c ∧ (l2 μ v c : ℂ) = ∑ i, ∑ j, c i * (starRingEnd ℂ) (c j) * gram μ v i j := by
  first | exact @GlobalTheory.HSAmp.gram_isHermitian_and_l2_eq_quadratic_form | exact GlobalTheory.HSAmp.gram_isHermitian_and_l2_eq_quadratic_form | (intros; apply GlobalTheory.HSAmp.gram_isHermitian_and_l2_eq_quadratic_form <;> assumption)
end _root_.GlobalTheory.T
