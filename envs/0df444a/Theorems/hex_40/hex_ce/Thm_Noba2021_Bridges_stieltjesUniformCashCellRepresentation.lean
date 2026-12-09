-- Prove2me | Theorems.hex_40.hex_ce.Thm_Noba2021_Bridges_stieltjesUniformCashCellRepresentation
-- name    : Noba2021.Bridges.stieltjesUniformCashCellRepresentation
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T19:33:33.418558+00:00
-- url     : https://prove2.me/theorems/40ceb783-0dcd-5b24-bcdd-98ff91b74f95
-- title:
--   Uniform time-cell regulator sum is an exact Stieltjes integral
-- statement:
--   The mesh cell containing a point is unique; represent its attached value as an indicator sum.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Theorems.hex_f2.hex_c5.Thm_Noba2021_Bridges_stieltjesGridCellFunctionIntegral
import Theorems.hex_b9.hex_ba.Thm_Noba2021_Bridges_uniformTimeGridCell
import Mathlib
open MeasureTheory Set Filter Noba2021
open scoped ENNReal NNReal BigOperators
set_option autoImplicit false

theorem Noba2021.Bridges.stieltjesUniformCashCellRepresentation (A : ℝ≥0 → ℝ) (hm : Monotone A) (h0 : 0 ≤ A 0)
    (hr : ∀ t, ContinuousWithinAt A (Ici t) t)
    (T : ℝ≥0) (hT : 0<T) (n : ℕ) (g : ℕ → ℝ) :
    let δ := T/((n:ℝ≥0)+1)
    let t (i : ℕ) := (i:ℝ≥0)*δ
    let k (s : ℝ) := ⌈s/(δ:ℝ)⌉₊ - 1
    IntegrableOn (fun s => g (k s)) (Ioc (0:ℝ) (T:ℝ)) (pathMeasure A) ∧
    (∫ s in Ioc (0:ℝ) (T:ℝ),g (k s) ∂pathMeasure A) =
      ∑ i ∈ Finset.range (n+1),g i*(A (t (i+1))-A (t i)) := by sorry
