-- Prove2me | Theorems.hex_3e.hex_67.Thm_Noba2021_Bridges_boundedUniformGridErrorVanishes
-- name    : Noba2021.Bridges.boundedUniformGridErrorVanishes
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T18:21:42.72739+00:00
-- url     : https://prove2.me/theorems/3e679639-066d-5827-9c8a-34537c59d1a1
-- title:
--   Vanishing summed error on a fixed-horizon uniform grid
-- statement:
--   On a fixed horizon the summed o(mesh) error tends to zero as the mesh shrinks.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
set_option autoImplicit false

theorem Noba2021.Bridges.boundedUniformGridErrorVanishes (T : ℝ) (hT : 0<T) (B : ℝ → ℝ)
    (hB : Tendsto B (𝓝[>] (0:ℝ)) (𝓝 0)) :
    let δ (n : ℕ) := T/((n:ℝ)+1)
    Tendsto (fun n : ℕ => ((n:ℝ)+1)*δ n*B (δ n)) atTop (𝓝 0) := by sorry
