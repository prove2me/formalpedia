-- Prove2me | Theorems.hex_09.hex_a0.Thm_Kyprianou_Ch09_sourceBVNegativeTailsFromStrictExponentLossV1
-- name    : Kyprianou.Ch09.sourceBVNegativeTailsFromStrictExponentLossV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T19:37:55.913595+00:00
-- url     : https://prove2.me/theorems/09a08045-8d23-5086-9e25-37e3812508fa
-- title:
--   Arbitrarily negative marginals from strict bounded-variation exponent loss
-- statement:
--   If the actual bounded-variation source has ψ(1)<d, then below any negative level some positive deterministic-time marginal has strictly positive probability.
-- source:
--   Kyprianou (2006), Chapter 9, supporting lemma.

import Definitions.hex_7a.hex_3f.Def_Kyprianou_Ch09_SourceCore
import Theorems.hex_7e.hex_d5.Thm_Kyprianou_Ch09_bvSubordinatorLaplaceLossV1
import Theorems.hex_ab.hex_b7.Thm_Kyprianou_Ch09_strictJumpLaplaceLossDoubleV1
import Theorems.hex_c0.hex_4a.Thm_Kyprianou_Ch09_negativeIncrementFromStrictJumpLossV1
import Theorems.hex_6b.hex_53.Thm_Kyprianou_Ch09_positiveFixedNegativeTailV1
import Theorems.hex_82.hex_ee.Thm_Kyprianou_Ch09_levyNegativeTailPropagationV1

open MeasureTheory Set Kyprianou.Ch09
open scoped NNReal
set_option autoImplicit false

theorem Kyprianou.Ch09.sourceBVNegativeTailsFromStrictExponentLossV1 {Ω : Type} [m : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (F : Filtration ℝ≥0 m)
    (X S : ℝ≥0 → Ω → ℝ) (ψ : ℝ → ℝ) (d : ℝ) (Jm : Measure ℝ)
    (hX : B1.SourceModel P X F) (hBV : B1.IsBVNegativeLevy P X ψ d S Jm)
    (hMeanLoss : ψ 1 < d) :
    ∀ a < 0, ∃ t : ℝ≥0, 0 < t ∧ 0 < P {ω | X t ω < a} := by sorry
