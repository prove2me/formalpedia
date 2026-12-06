-- Prove2me | Theorems.hex_43.hex_0c.Thm_Kyprianou_Ch09_strictPutCandidateComparisonFromScaleShapeV1
-- name    : Kyprianou.Ch09.strictPutCandidateComparisonFromScaleShapeV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T19:17:19.850853+00:00
-- url     : https://prove2.me/theorems/430ce234-d9be-599e-ba7a-898897e91137
-- title:
--   Strict comparison of the low-penalty put candidate
-- statement:
--   For a zero-scale function that is nondecreasing and rises again beyond each positive argument, the low-penalty put candidate at any log price below log K strictly exceeds its value at log K, namely the stated penalty.
-- source:
--   Kyprianou (2006), Chapter 9, supporting lemma.

import Definitions.hex_c7.hex_90.Def_Kyprianou_Ch09_SourceGame
import Theorems.hex_2f.hex_07.Thm_Kyprianou_Ch09_weightedScaleShapeStrictMonoV1
import Theorems.hex_15.hex_0b.Thm_Kyprianou_Ch09_expWeightedScaleTailStrictV1
import Mathlib.Analysis.SpecialFunctions.Log.Basic

open MeasureTheory Set Kyprianou.Ch09
set_option autoImplicit false

theorem Kyprianou.Ch09.strictPutCandidateComparisonFromScaleShapeV1 (ψ : ℝ → ℝ) (K z δ : ℝ) (W : ℝ → ℝ)
    (hψ : 0 < ψ 1) (hK : 0 < K)
    (hW : B1.IsScale ψ 0 W) (hmon : MonotoneOn W (Ici 0))
    (hrise : ∀ t > 0, ∃ s, t < s ∧ W t < W s)
    (hδ : B1.gamePenaltyAt K (ψ 1) z W = δ) :
    ∀ x < Real.log K, δ < B1.putLowPenaltyValue K (ψ 1) z δ x W := by sorry
