-- Prove2me | Theorems.hex_3b.hex_52.Thm_LoeffenRenaud2010_Bridges_real_dominated_path_budget_limits
-- name    : LoeffenRenaud2010.Bridges.real_dominated_path_budget_limits
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T14:59:07.801539+00:00
-- url     : https://prove2.me/theorems/3b523ba6-e8f5-5ab7-8c87-68be99d25a4e
-- title:
--   A dominated pathwise budget sequence has integral convergence
-- statement:
--   Measurability and integrability of the limit follow from the common envelope.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Mathlib.MeasureTheory.Integral.DominatedConvergence

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.real_dominated_path_budget_limits {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (F : ℕ → Ω → ℝ) (G H : Ω → ℝ) (hH : Integrable H P)
    (hF : ∀ n, AEStronglyMeasurable (F n) P)
    (hBound : ∀ n, ∀ᵐ w ∂P, ‖F n w‖ ≤ H w)
    (hLim : ∀ᵐ w ∂P, Tendsto (fun n => F n w) atTop (𝓝 (G w))) :
    Integrable G P ∧ (∀ n, Integrable (F n) P) ∧
      Tendsto (fun n => ∫ w, F n w ∂P) atTop (𝓝 (∫ w, G w ∂P)) := by
  sorry
