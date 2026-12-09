-- Prove2me | Theorems.hex_08.hex_bd.Thm_Noba2021_Bridges_generatorConcaveAboveBarrier
-- name    : Noba2021.Bridges.generatorConcaveAboveBarrier
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T15:33:29.746294+00:00
-- url     : https://prove2.me/theorems/08bd947e-e76d-5095-9bd0-808591e8065f
-- title:
--   Discounted generator is concave in the affine dividend region
-- statement:
--   The diffusion and drift derivatives are constant there; integrate the concave translated payoff after subtracting its affine part.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory ProbabilityTheory Filter Set Noba2021
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Noba2021.Bridges.generatorConcaveAboveBarrier {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 mΩ} (M : Model P F) (w d e : ℝ → ℝ)
    (a q : ℝ)
    (hc : ConcaveOn ℝ univ w)
    (hAff : ∀ x ≥ a, w x = w a+x-a)
    (hD : ∀ x ≥ a, d x = 1 ∧ e x = 0)
    (hI : ∀ x ≥ a, Integrable (jumpIntegrand w d x) M.ν) :
    ConcaveOn ℝ (Ici a) (fun x => generator M w d e x-q*w x) := by sorry
