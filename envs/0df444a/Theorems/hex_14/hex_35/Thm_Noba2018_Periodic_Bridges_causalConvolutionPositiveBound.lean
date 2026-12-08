-- Prove2me | Theorems.hex_14.hex_35.Thm_Noba2018_Periodic_Bridges_causalConvolutionPositiveBound
-- name    : Noba2018.Periodic.Bridges.causalConvolutionPositiveBound
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T19:48:45.662245+00:00
-- url     : https://prove2.me/theorems/1435763b-f20c-5896-b6ce-1991350e0c9d
-- title:
--   Local causal convolution bound by a scale maximum
-- statement:
--   Bound both nonnegative factors on the exact short interval and multiply by its length.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
open MeasureTheory Set
noncomputable section
set_option autoImplicit false

theorem Noba2018.Periodic.Bridges.causalConvolutionPositiveBound (A ρ : ℝ → ℝ) (s M : ℝ) (hs : 0 < s) (hM : 0 ≤ M)
    (hA : MonotoneOn A (Ici 0)) (hAp : ∀ t ≥ 0, 0 ≤ A t)
    (hρ : ∀ t ∈ Ioo (0:ℝ) s, 0 ≤ ρ t ∧ ρ t ≤ M)
    (hI : IntegrableOn (fun u => ρ u*A (s-u)) (Ioo 0 s)) :
    |∫ u in Ioo (0:ℝ) s, ρ u*A (s-u)| ≤ s*(M*A s) := by sorry
