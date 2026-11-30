-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_SliceFormMass_exists_bound_284c38288ac9
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T11:54:16.30968+00:00
-- url     : https://prove2.me/submissions/8df52090-b914-496b-b176-8e86e3fa7823

import Mathlib
import Definitions.hex_76.hex_58.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceFormMass
import Definitions.hex_44.hex_29.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceIdeal
import Definitions.hex_0c.hex_16.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceMassFinite
import Definitions.hex_b5.hex_f2.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSheetFormCompare
import Definitions.hex_23.hex_88.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSheetSumMeasurable
import Definitions.hex_c4.hex_1d.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PCutOffGradient
import Definitions.hex_70.hex_64.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_LogIntegrableOnOfLogIntegrable
import Definitions.hex_2c.hex_85.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceFormMass

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial MeasureTheory Matrix ComplexSets
open scoped ContDiff
open GroundTheory.Heights₂.Heights.SliceFormMass
namespace GroundTheory.Heights₂.Heights.SliceFormMass
theorem _root_.solution {n : ℕ} (f : (Fin n → ℂ) → ℝ)
    (hf0 : ∀ (t : ℂ) (x : Fin n → ℂ), t ≠ 0 → f (t • x) = f x) (hfc : ContinuousOn f {x | x ≠ 0}) :
    ∃ M : ℝ, ∀ x : Fin n → ℂ, x ≠ 0 → |f x| ≤ M := by
  have hS : Metric.sphere (0 : Fin n → ℂ) 1 ⊆ {x | x ≠ 0} := by
    intro x hx hx0
    rw [hx0, mem_sphere_zero_iff_norm, norm_zero] at hx
    exact zero_ne_one hx
  obtain ⟨M, hM⟩ := (isCompact_sphere (0 : Fin n → ℂ) 1).exists_bound_of_continuousOn (hfc.mono hS)
  refine ⟨M, fun x hx => ?_⟩
  have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have ht : ((‖x‖⁻¹ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (inv_ne_zero hn)
  rw [← hf0 _ x ht, ← Real.norm_eq_abs]
  refine hM _ ?_
  rw [mem_sphere_zero_iff_norm, norm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (norm_nonneg x)), inv_mul_cancel₀ hn]
end GroundTheory.Heights₂.Heights.SliceFormMass
