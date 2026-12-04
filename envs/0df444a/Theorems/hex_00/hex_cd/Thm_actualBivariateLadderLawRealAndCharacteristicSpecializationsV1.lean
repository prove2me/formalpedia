-- Prove2me | Theorems.hex_00.hex_cd.Thm_actualBivariateLadderLawRealAndCharacteristicSpecializationsV1
-- name    : actualBivariateLadderLawRealAndCharacteristicSpecializationsV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T22:07:12.713751+00:00
-- url     : https://prove2.me/theorems/00cd64d1-03ef-54a4-91b5-0e1010706d4f
-- title:
--   Real Laplace and characteristic specializations of an actual ladder exponent
-- statement:
--   The complex bivariate transform law of an actual inverse ladder clock yields its real two-coordinate Laplace transform and the characteristic transform of its height on survival. The real part of the complex exponent determines the real Laplace transform, since the real integral is nonnegative.
-- source:
--   Kyprianou (2006), Chapter 7: actual bivariate ladder law specializations.

import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Tactic.Ring
open MeasureTheory Filter Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

theorem actualBivariateLadderLawRealAndCharacteristicSpecializationsV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (X : NNReal → Ω → ℝ) (L : NNReal → Ω → NNReal)
    (κ : ℂ → ℂ → ℂ)
    (hκ : ∀ (a b : ℂ), 0 ≤ a.re → 0 ≤ b.re → ∀ r : NNReal,
      (∫ w, let t := inverseLocalTime L r w
        if t = ⊤ then 0 else Complex.exp (-(a * (↑((t.untopD 0 : NNReal) : ℝ) : ℂ) +
          b * (↑(runningMaximum X (t.untopD 0) w) : ℂ))) ∂P) =
        Complex.exp (-(↑(r : ℝ) : ℂ)*κ a b)) :
    (∀ (a b : ℝ), 0 ≤ a → 0 ≤ b → ∀ r : NNReal,
      (∫ w, let t := inverseLocalTime L r w
        if t = ⊤ then 0 else Real.exp (-a * ((t.untopD 0 : NNReal):ℝ) -
          b * runningMaximum X (t.untopD 0) w) ∂P) =
        Real.exp (-(r:ℝ)*(κ (a:ℂ) (b:ℂ)).re)) ∧
      (∀ (r : NNReal) (θ : ℝ),
      (∫ w, let t := inverseLocalTime L r w
        if t = ⊤ then 0 else Complex.exp
          (Complex.I * (θ:ℂ) * (↑(runningMaximum X (t.untopD 0) w):ℂ)) ∂P) =
        Complex.exp (-(↑(r : ℝ) : ℂ)*κ 0 (-(Complex.I*(θ:ℂ))))) := by sorry
