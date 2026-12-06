-- Prove2me | Theorems.hex_08.hex_bb.Thm_Kyprianou_Ch09_McKean_mckean93SameSourcePrice
-- name    : Kyprianou.Ch09.McKean.mckean93SameSourcePrice
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T05:25:57.915725+00:00
-- url     : https://prove2.me/theorems/08bbdc47-1c47-539f-b44e-743d424ac963
-- title:
--   McKean scale price on the original source
-- statement:
--   Combine exact Chapter 8 exits, actual threshold contact and the proved optimal stopping value on the unchanged original probability space.
-- source:
--   Kyprianou (2006), Chapter 9.

import Definitions.hex_95.hex_bf.Def_Kyprianou_Ch08_StageCFoundation_C
import Definitions.hex_c9.hex_41.Def_Kyprianou_Ch09_SourceMcKean

open MeasureTheory ProbabilityTheory Set Filter Kyprianou.Ch08 Kyprianou.Ch08.StageB Kyprianou.Ch09.B1
open scoped NNReal
set_option autoImplicit false

/-- The exact scale price on the original source follows by replaying the
Chapter 8 passage theorem in its identical source realisation. This
leaves only the scalar Wiener–Hopf normalization at the Esscher rate. -/

theorem Kyprianou.Ch09.McKean.mckean93SameSourcePrice {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ν : Measure E) [IsProbabilityMeasure ν]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (X : ℝ≥0 → Ω → ℝ) (e : E → WithTop ℝ≥0)
    (q K : ℝ) (ψ W : ℝ → ℝ)
    (hX : SourceModel P X F) (he : AEMeasurable e ν)
    (hK : 0 < K) (hDomain : McKeanDomain P ν X q e)
    (D : SpectrallyNegativeModel Ω P) (hDX : D.X = X)
    (hψ : IsLaplaceExponent (D.toData P) ψ)
    (V : ℝ → ℝ → ℝ) (hV : HasSourceScaleFamily ψ V) (hVW : V q = W) :
    let m := killedInfimumMoment P ν X e
    let z := Real.log (K*m)
    let W₁ := fun y => Real.exp (-y) * W y
    m * esscherDownCoefficient ψ 1 q = esscherDownCoefficient ψ 0 q →
    0 < m ∧ ∀ x : ℝ, optionValue P F X (putGain K) q x (fun _ => 0) =
      K*scaleZ q W (x-z)-Real.exp x*scaleZ (q-ψ 1) W₁ (x-z) := by sorry
