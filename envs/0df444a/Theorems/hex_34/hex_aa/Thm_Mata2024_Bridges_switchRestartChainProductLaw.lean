-- Prove2me | Theorems.hex_34.hex_aa.Thm_Mata2024_Bridges_switchRestartChainProductLaw
-- name    : Mata2024.Bridges.switchRestartChainProductLaw
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T20:12:48.275649+00:00
-- url     : https://prove2.me/theorems/34aa1656-f772-5dce-9683-765dded9b4c5
-- title:
--   Switch Restart Chain Product Law
-- statement:
--   Switch Restart Chain Product Law. Exact supporting result for the fixed-barrier regime-switching restart and discounted continuation.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem Mata2024.Bridges.switchRestartChainProductLaw {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E] [MeasurableSpace E]
    (S : SwitchingModel E Ω) (hS : IsMAP S) (i j : E) :
    let G (m : ℕ) (ω : Ω) (k : ℕ) := (S.state (m+k+1) ω,S.hold (m+k) ω)
    let B : Set Ω := {ω | S.state 1 ω = j}
    ((S.Pmap i).restrict B).map (fun ω => (S.hold 0 ω,G 1 ω)) =
      (((S.Pmap i).restrict B).map (S.hold 0)).prod ((S.Pmap j).map (G 0)) := by sorry
