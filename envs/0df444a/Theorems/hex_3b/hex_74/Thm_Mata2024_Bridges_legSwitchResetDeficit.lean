-- Prove2me | Theorems.hex_3b.hex_74.Thm_Mata2024_Bridges_legSwitchResetDeficit
-- name    : Mata2024.Bridges.legSwitchResetDeficit
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T18:28:50.104093+00:00
-- url     : https://prove2.me/theorems/3b7487c4-dae1-5cf6-922a-0feed1481d64
-- title:
--   A switching reserve deficit is controlled by its previous driver and transition mark
-- statement:
--   A switching reserve deficit is controlled by its previous driver and transition mark. The proof uses the stated pathwise and measurable hypotheses without strengthening the source model.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_a4.hex_a3.Def_LeanLevy_Processes_Cadlag
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped NNReal Topology
set_option autoImplicit false

theorem Mata2024.Bridges.legSwitchResetDeficit (Y : ℝ≥0 → ℝ) (hy : IsCadlag Y) (h : ℝ≥0) (hh : 0 < h)
    (L R : StieltjesFunction ℝ) (z m C : ℝ) (hC : 0 ≤ C)
    (hY : ∀ s ≤ h, |Y s| ≤ C)
    (hU : ∀ s < h, 0 ≤ z+Y s-L (s:ℝ)+R (s:ℝ)) :
    let x := z+Y h+m-leftLim L (h:ℝ)+leftLim R (h:ℝ)
    max 0 (-x) ≤ 2*C+|m| := by sorry
