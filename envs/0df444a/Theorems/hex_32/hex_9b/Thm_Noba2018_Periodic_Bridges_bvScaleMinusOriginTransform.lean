-- Prove2me | Theorems.hex_32.hex_9b.Thm_Noba2018_Periodic_Bridges_bvScaleMinusOriginTransform
-- name    : Noba2018.Periodic.Bridges.bvScaleMinusOriginTransform
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T19:48:48.504946+00:00
-- url     : https://prove2.me/theorems/329bc5e2-b42d-57ac-82f2-4b314971445f
-- title:
--   Laplace transform of a bounded-variation scale centred at zero
-- statement:
--   Subtract the known constant scale value at zero and substitute the actual Lévy deficit equality.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Theorems.hex_96.hex_eb.Thm_Noba2018_Periodic_Bridges_boundedActualOrigin
import Theorems.hex_95.hex_2c.Thm_AvramDividend_Classical_bv_exponent_negative_jump_deficit_exact
import Theorems.hex_f8.hex_9e.Thm_AvramDividend_Classical_positive_laplace_constant_reference
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Noba2018.Periodic
open scoped NNReal ENNReal
noncomputable section
set_option autoImplicit false

theorem Noba2018.Periodic.Bridges.bvScaleMinusOriginTransform {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskModel L)
    (q : ℝ) (W : ℝ → ℝ) (hW : IsScaleFunction L q W) (hBV : L.BoundedVariation) :
    let F (t : ℝ) := W t-W 0
    let N (θ : ℝ) := q+∫ y in Iio (0 : ℝ), (1-Real.exp (θ*y)) ∂L.ν
    let D (θ : ℝ) := L.drift*(L.ψ θ-q)
    ∀ θ ≥ 1, q < L.ψ θ →
      IntegrableOn (fun t => Real.exp (-θ*t)*F t) (Ioi 0) ∧
        (∫ t in Ioi (0 : ℝ), Real.exp (-θ*t)*F t) = N θ/(θ*D θ) := by sorry
