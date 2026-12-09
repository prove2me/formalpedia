-- Prove2me | Theorems.hex_08.hex_70.Thm_Noba2021_Bridges_bvScaledMarginalConvergesToDrift
-- name    : Noba2021.Bridges.bvScaledMarginalConvergesToDrift
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T19:33:50.17217+00:00
-- url     : https://prove2.me/theorems/08708736-947d-50ed-b8cc-4726eb13148c
-- title:
--   Bounded-variation small-time scaled marginals converge weakly to the effective drift
-- statement:
--   The uncompensated jump exponent tends to zero after scaling. This holds for all signs of the deterministic drift.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_f7.hex_a4.Thm_Noba2021_Bridges_bvUncompensatedMarginalChar
import Theorems.hex_e6.hex_89.Thm_Noba2021_Bridges_finiteVariationScaledJumpExponentLimit
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Noba2021.Bridges.bvScaledMarginalConvergesToDrift {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (hBV : BV M) (hBig : IntegrableOn (fun z : ℝ => |z|) {z : ℝ | 1≤|z|} M.ν) :
    let t (n : ℕ) : ℝ≥0 := 1/((n:ℝ≥0)+1)
    let b := M.γ-(∫ z in {z : ℝ | |z|<1}, z ∂M.ν)
    ∃ (μ : ℕ → ProbabilityMeasure ℝ) (ζ : ProbabilityMeasure ℝ),
      (∀ n, (μ n : Measure ℝ)=P.map (fun ω => M.X (t n) ω/(t n:ℝ))) ∧
      (ζ:Measure ℝ)=Measure.dirac b ∧ Tendsto μ atTop (𝓝 ζ) := by sorry
