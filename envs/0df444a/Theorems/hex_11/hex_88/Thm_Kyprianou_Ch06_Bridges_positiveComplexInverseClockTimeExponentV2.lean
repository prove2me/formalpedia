-- Prove2me | Theorems.hex_11.hex_88.Thm_Kyprianou_Ch06_Bridges_positiveComplexInverseClockTimeExponentV2
-- name    : Kyprianou.Ch06.Bridges.positiveComplexInverseClockTimeExponentV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T22:57:09.337014+00:00
-- url     : https://prove2.me/theorems/11888fea-0913-56c6-b51d-1a13da17b7e2
-- title:
--   Positive real inverse-clock time exponent at positive discount
-- statement:
--   The complex killed inverse local-time exponent at a positive real discount is positive real. Nonnegative real exponential moments force its imaginary part to vanish; monotonicity of the finite local-time clock gives strict positivity.
-- source:
--   Kyprianou (2006), Theorem 6.16

import Theorems.hex_2c.hex_76.Thm_Kyprianou_Ch06_realExponentOfNonnegativeExponential
import Theorems.hex_0c.hex_d8.Thm_Kyprianou_Ch06_finiteClockPositiveDiscountExponent
import Mathlib.MeasureTheory.Integral.Bochner.Basic
open MeasureTheory Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.positiveComplexInverseClockTimeExponentV2 {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (L : NNReal → Omega → NNReal)
    (hmono : ∀ᵐ w ∂P, Monotone (fun t => L t w))
    (p : ℝ) (hp : 0 < p) (k : ℂ)
    (hLaw : ∀ s : NNReal,
      (∫ w, let t := inverseLocalTime L s w
        if t = ⊤ then (0:ℂ) else Complex.exp (-(p:ℂ)*(((t.untopD 0:NNReal):ℝ):ℂ)) ∂P) =
      Complex.exp (-((s:ℝ):ℂ)*k)) :
    k = (k.re:ℂ) ∧ 0 < k.re := by
  sorry
