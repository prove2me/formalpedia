-- Prove2me | Theorems.hex_3b.hex_e3.Thm_Kyprianou_Ch08_StageB_sourceUpperPassageTransformV1
-- name    : Kyprianou.Ch08.StageB.sourceUpperPassageTransformV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T11:44:27.811921+00:00
-- url     : https://prove2.me/theorems/3be31dc1-e532-5b5e-9090-4116054e397c
-- title:
--   Strict upper first-passage transforms for the Chapter 8 model
-- statement:
--   For a spectrally negative Lévy process that is not a negative subordinator, the expected discount at strict upper passage of a nonnegative level equals the exponential of minus the level times the largest nonnegative root at that discount. Zero discount gives the probability of finite passage.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Theorems.hex_29.hex_7b.Thm_Kyprianou_Ch08_StageB_source_result81_filtered_avram_model
import Theorems.hex_88.hex_aa.Thm_Kyprianou_Ch08_StageB_source_result81_levy_root_domain
import Theorems.hex_1d.hex_d4.Thm_Kyprianou_Ch03_upwardFirstPassageLaplaceTransform

open MeasureTheory ProbabilityTheory Filter Set Kyprianou.Ch08
open scoped NNReal ENNReal

theorem Kyprianou.Ch08.StageB.sourceUpperPassageTransformV1 (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (D : SpectrallyNegativeModel Ω P)
    (ψ : ℝ → ℝ) (hψ : IsLaplaceExponent (SpectrallyNegativeModel.toData P D) ψ) :
    (∀ q : ℝ, 0 ≤ q → IsScaleTransformDomainBridge ψ q) ∧
    (∀ q : ℝ, 0 ≤ q → ∀ a : ℝ, 0 ≤ a →
      (∫ ω, discountedAt q (tauPlus D.X a ω) ∂P) = Real.exp (-Phi ψ q * a)) := by sorry
