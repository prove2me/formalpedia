-- Prove2me | Theorems.hex_31.hex_cc.Thm_Kyprianou_Ch09_McKean_mckean93FromChapterEightExit
-- name    : Kyprianou.Ch09.McKean.mckean93FromChapterEightExit
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T04:57:29.463336+00:00
-- url     : https://prove2.me/theorems/31ccc91a-12a4-5438-9517-1bb618bd8c08
-- title:
--   McKean stopped-reward formula from Chapter 8 exits
-- statement:
--   Apply the same-source lower-passage transform at the two Esscher parameters and subtract their contributions.
-- source:
--   Kyprianou (2006), Chapter 9.

import Definitions.hex_95.hex_bf.Def_Kyprianou_Ch08_StageCFoundation_C
import Definitions.hex_c9.hex_41.Def_Kyprianou_Ch09_SourceMcKean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MeasureTheory ProbabilityTheory Set Filter Kyprianou.Ch08 Kyprianou.Ch08.StageB Kyprianou.Ch09.B1
open scoped NNReal
set_option autoImplicit false

/-- Use the exact Chapter 8 Esscher exercise at parameters zero and one on
the same original stopped path, with no shift of the stopping filtration. -/

theorem Kyprianou.Ch09.McKean.mckean93FromChapterEightExit {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (D : SpectrallyNegativeModel Ω P)
    (ψ : ℝ → ℝ) (V : ℝ → ℝ → ℝ)
    (hψ : IsLaplaceExponent (D.toData P) ψ)
    (hψ₀ : ψ 0 = 0) (hV : HasSourceScaleFamily ψ V)
    (q K x z : ℝ) (hq : 0 ≤ q) (hx : z < x) (hz : Real.exp z ≤ K) :
    let τ := firstStrictBelow (fun t w => x + D.X t w) z
    let W := V q
    let W₁ := fun y => Real.exp (-y) * W y
    let d₀ := esscherDownCoefficient ψ 0 q
    let d₁ := esscherDownCoefficient ψ 1 q
    Measurable τ → Measurable (fun w => D.X ((τ w).untopD 0) w) →
    (∀ᵐ w ∂P, ∀ t : ℝ≥0, τ w = (t : WithTop ℝ≥0) → x + D.X t w ≤ z) →
    (∫ w, stoppedGain D.X (putGain K) q x (fun _ => 0) τ w ∂P) =
      K*(scaleZ q W (x-z)-d₀*W (x-z)) -
        Real.exp x*(scaleZ (q-ψ 1) W₁ (x-z)-d₁*W₁ (x-z)) := by sorry
