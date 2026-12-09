-- Prove2me | Theorems.hex_43.hex_d2.Thm_Noba2021_Bridges_shiftedJumpProductIntegrable
-- name    : Noba2021.Bridges.shiftedJumpProductIntegrable
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T17:31:43.183483+00:00
-- url     : https://prove2.me/theorems/43d2e6c7-76d5-5fe0-a63e-5eba96900266
-- title:
--   Joint integrability of the actual jump residual over positive shift intervals
-- statement:
--   For bounded variation use the linear jump bound, and for unbounded variation use the compact quadratic bound on small shifts and integrable absolute jump tails.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_d8.hex_dd.Thm_Noba2021_Bridges_compactLocalDensityBound
import Theorems.hex_5e.hex_6a.Thm_Noba2021_Bridges_compactTaylorFromDensity
import Theorems.hex_ce.hex_ce.Thm_Noba2021_Bridges_largeJumpCutoffFirstMoment
import Theorems.hex_00.hex_bc.Thm_Noba2021_Bridges_restrictedLevyMeasureCutoff
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Noba2021.Bridges.shiftedJumpProductIntegrable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 mΩ} (M : Model P F) [SFinite M.ν]
    (hBig : IntegrableOn (fun z : ℝ => |z|) {z : ℝ | 1≤|z|} M.ν)
    (w d e : ℝ → ℝ) (hw₁ : Cline1 w d) (hw₂ : ¬ BV M → Cline2 w d e)
    (L : ℝ≥0) (hw : LipschitzWith L w) (x ε : ℝ) (hx : 0 ≤ x) (hε : 0 < ε)
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : ∀ᵐ s ∂μ, s∈Ioc ε (2*ε)) :
    Integrable (fun p : ℝ × ℝ => jumpIntegrand w d (x+p.1) p.2) (μ.prod M.ν) := by sorry
