-- Prove2me | Theorems.hex_00.hex_d7.Thm_Mata2024_Bridges_switchCadlag
-- name    : Mata2024.Bridges.switchCadlag
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T19:32:24.890254+00:00
-- url     : https://prove2.me/theorems/00d7bdcf-1782-5e34-a89c-cfee2a95ee17
-- title:
--   The concatenated regime-switching driver is càdlàg
-- statement:
--   Within a regime the driver is a translated càdlàg path. At a switch the left limit comes from the previous segment.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Mata2024.Bridges.switchCadlag {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E] [MeasurableSpace E]
    (S : SwitchingModel E Ω) (hS : IsMAP S) (i : E) :
    ∀ᵐ ω ∂S.Pmap i, IsCadlag (fun t => S.X t ω) := by sorry
