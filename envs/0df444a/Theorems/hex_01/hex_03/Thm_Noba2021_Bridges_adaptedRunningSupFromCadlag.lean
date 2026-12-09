-- Prove2me | Theorems.hex_01.hex_03.Thm_Noba2021_Bridges_adaptedRunningSupFromCadlag
-- name    : Noba2021.Bridges.adaptedRunningSupFromCadlag
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T15:31:27.370984+00:00
-- url     : https://prove2.me/theorems/01030ac8-f54a-546b-abda-8449d4362f56
-- title:
--   Running supremum of an adapted càdlàg process is adapted
-- statement:
--   Use clamped rational coordinates in each past sigma field.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_80.hex_e4.Def_LevyExtrema_SBA_runSup
import Definitions.hex_a4.hex_a3.Def_LeanLevy_Processes_Cadlag
import Theorems.hex_db.hex_7f.Thm_Noba2021_Bridges_runningSupForCadlag
import Theorems.hex_c0.hex_ba.Thm_Noba2021_Bridges_measurableEverywhereCompactPathSup
import Theorems.hex_6f.hex_a7.Thm_Noba2021_Bridges_cadlagCompactBound
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Noba2021.Bridges.adaptedRunningSupFromCadlag {Ω : Type} [mΩ : MeasurableSpace Ω] (F : Filtration ℝ≥0 mΩ)
    (X : ℝ≥0 → Ω → ℝ) (hXa : Adapted F X)
    (hX : ∀ ω, IsCadlag (fun t => X t ω)) (h0 : ∀ ω, X 0 ω = 0) :
    Adapted F (fun t ω => LevyExtrema.SBA.runSup (fun s => X s ω) t) := by sorry
