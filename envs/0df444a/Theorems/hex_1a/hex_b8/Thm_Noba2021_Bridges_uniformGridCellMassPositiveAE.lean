-- Prove2me | Theorems.hex_1a.hex_b8.Thm_Noba2021_Bridges_uniformGridCellMassPositiveAE
-- name    : Noba2021.Bridges.uniformGridCellMassPositiveAE
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T19:33:01.165062+00:00
-- url     : https://prove2.me/theorems/1ab8fc3e-1b8b-55bc-84d0-7c49d5ce3ba9
-- title:
--   Almost every regulator time lies in a grid cell with positive regulator mass
-- statement:
--   No mass is charged to any cell of measure zero; enforce this on all countably many meshes simultaneously.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Theorems.hex_b9.hex_ba.Thm_Noba2021_Bridges_uniformTimeGridCell
import Mathlib
open MeasureTheory Set Filter
open scoped ENNReal
set_option autoImplicit false

theorem Noba2021.Bridges.uniformGridCellMassPositiveAE (μ : Measure ℝ) (T : ℝ) (hT : 0 < T) :
    let δ (n : ℕ) := T/((n:ℝ)+1)
    let k (n : ℕ) (s : ℝ) := ⌈s/δ n⌉₊ - 1
    ∀ᵐ s ∂μ.restrict (Ioc 0 T), ∀ n,
      0 < μ (Ioc ((k n s:ℝ)*δ n) (((k n s:ℝ)+1)*δ n)) := by sorry
