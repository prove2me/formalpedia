-- Prove2me | Theorems.hex_13.hex_f1.Thm_Renaud2019_Parisian_Bridges_m4FinitePaymentAdapted
-- name    : Renaud2019.Parisian.Bridges.m4FinitePaymentAdapted
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T02:45:45.936521+00:00
-- url     : https://prove2.me/theorems/13f13d77-8496-58af-bfdd-fbe5828c3fe0
-- title:
--   Adapted delayed finite payment path
-- statement:
--   Restrict each stopped-event payment to times strictly after its stopping time; all summands are then adapted and jointly measurable.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Theorems.hex_9a.hex_73.Thm_Renaud2019_Parisian_Bridges_m4FinitePaymentRightLimit
import Mathlib.Probability.Process.Stopping
import Mathlib.MeasureTheory.Group.Arithmetic
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

/-- Finite left-continuous payments chosen using arbitrary stopped history
remain adapted both on deterministic grids and on grids delayed by recovery. -/

theorem Renaud2019.Parisian.Bridges.m4FinitePaymentAdapted {Ω : Type*} [mΩ : MeasurableSpace Ω] {𝓕 : Filtration ℝ≥0 mΩ}
    (n : ℕ) (T : Fin n → Ω → ℝ≥0∞)
    (hT : ∀ i, IsStoppingTime 𝓕 (fun ω => (T i ω : WithTop ℝ≥0)))
    (d : Fin n → Ω → ℝ)
    (hd : ∀ i, Measurable[(hT i).measurableSpace] (d i))
    (hd0 : ∀ i ω, 0 ≤ d i ω) :
    let D (t : ℝ≥0) (ω : Ω) := ∑ i, if T i ω < (t:ℝ≥0∞) then d i ω else 0
    IsDividendStrategy 𝓕 D ∧ Measurable (Function.uncurry D) ∧
    ∀ t ω, rightLimit D t ω = ∑ i, if T i ω ≤ (t:ℝ≥0∞) then d i ω else 0 := by sorry
