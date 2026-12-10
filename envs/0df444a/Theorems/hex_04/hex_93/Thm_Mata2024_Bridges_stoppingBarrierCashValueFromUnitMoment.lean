-- Prove2me | Theorems.hex_04.hex_93.Thm_Mata2024_Bridges_stoppingBarrierCashValueFromUnitMoment
-- name    : Mata2024.Bridges.stoppingBarrierCashValueFromUnitMoment
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T19:02:21.986553+00:00
-- url     : https://prove2.me/theorems/04932e0f-0f5c-5255-afdb-bcf02561ebdd
-- title:
--   StoppingBarrierCashValueFromUnitMoment
-- statement:
--   Exact Lean-checked bridge for the candidate barrier generator equation.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Mata2024.Bridges.stoppingBarrierCashValueFromUnitMoment {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Noba2021.Model P F) (hM : Integrable (M.X 1) P)
    (a q x β : ℝ) (ha : 0 < a) (hq : 0 < q)
    (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime F τ)
    (U : Ω → ℝ) (hU : Measurable[hτ.measurableSpace] U)
    (hBefore : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      (t:WithTop ℝ≥0)<τ ω → x+M.X t ω∈Icc 0 a)
    (hValue : ∀ᵐ ω ∂P, ∀ s : ℝ≥0,
      τ ω=(s:WithTop ℝ≥0) → U ω=x+M.X s ω) :
    Integrable (fun ω => Noba2021.disc q (τ ω)*Noba2021.v M q β a (U ω)) P ∧
    Noba2021.v M q β a x = ∫ ω, Noba2021.disc q (τ ω)*Noba2021.v M q β a (U ω) ∂P := by sorry
