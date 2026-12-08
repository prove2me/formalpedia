-- Prove2me | Theorems.hex_0a.hex_a4.Thm_Noba2018_Periodic_Bridges_cash_expectation_recursion
-- name    : Noba2018.Periodic.Bridges.cash_expectation_recursion
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T19:58:49.143231+00:00
-- url     : https://prove2.me/theorems/0aa4ede0-16c5-5ed4-964f-d9d31166e705
-- title:
--   Conditional restarted cash expectation recurrence
-- statement:
--   Conditional restarted cash expectation recurrence.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Tactic
import Definitions.hex_cb.hex_35.Def_Noba2018_Periodic_PathRestart
import Theorems.hex_c6.hex_10.Thm_Noba2018_Periodic_PathRestart_pathwise_splice
open MeasureTheory Set Filter Noba2018.Periodic.PathRestart
open scoped NNReal ENNReal _root_.Classical
set_option autoImplicit false
noncomputable section
open MeasureTheory Set

theorem Noba2018.Periodic.Bridges.cash_expectation_recursion {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (K : Measure ℝ) (q x b : ℝ)
    (X : ℝ≥0 → Ω → ℝ) (T : ℕ → Ω → ℝ≥0)
    (ht : ∀ w, StrictMono (fun j => T j w))
    (hdiv : ∀ w, Tendsto (fun j => T j w) atTop atTop)
    (hp : Measurable (fun w => ((fun t => X t w),(fun n => T n w))))
    (H : Ω → ℝ≥0 × ℝ × Bool) (hmH : Measurable H)
    (hH : ∀ w, H w = (T 0 w,x+X (T 0 w) w,if ∀ t < T 0 w, 0 ≤ x+X t w then true else false))
    (Y : Ω → (ℝ≥0 → ℝ) × (ℕ → ℝ≥0)) (hmY : Measurable Y)
    (hY : ∀ w, Y w = ((fun t => X (T 0 w+t) w-X (T 0 w) w), (fun n => T (n+1) w-T 0 w)))
    (hP : P.map (fun w => (H w,Y w)) =
      (P.map H).prod (P.map (fun w => ((fun t => X t w),(fun n => T n w)))))
    (hK : ∀ F : ℝ → ℝ≥0∞, Measurable F →
      (∫⁻ y, F y ∂K) = ∫⁻ w, (if (H w).2.2 then ENNReal.ofReal (Real.exp (-q*((H w).1 : ℝ))) else 0) *
        F (H w).2.1 ∂P)
    (G : ℕ → (ℝ × ((ℝ≥0 → ℝ) × (ℕ → ℝ≥0))) → ℝ≥0∞)
    (hmG : ∀ n, Measurable (G n))
    (hG₀ : ∀ n z w, G n (z,(fun t => X t w),(fun j => T j w)) =
      pathBarrierEarned (fun t => X t w) (fun j => T j w) q z b n)
    (hG₁ : ∀ n z w, G n (z,Y w) = pathBarrierEarned (Y w).1 (Y w).2 q z b n) :
    let E := fun n z => ∫⁻ w, pathBarrierEarned (fun t => X t w) (fun j => T j w) q z b n ∂P
    (∀ n, Measurable (E n)) ∧
    E 0 x = ∫⁻ y, ENNReal.ofReal (max 0 (y-b)) ∂K ∧
    (∀ n, E (n+1) x = ∫⁻ y, E n (min b y) ∂K) := by sorry
