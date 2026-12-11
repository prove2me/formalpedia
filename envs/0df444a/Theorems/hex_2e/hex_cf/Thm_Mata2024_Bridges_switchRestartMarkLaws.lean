-- Prove2me | Theorems.hex_2e.hex_cf.Thm_Mata2024_Bridges_switchRestartMarkLaws
-- name    : Mata2024.Bridges.switchRestartMarkLaws
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T20:14:20.966773+00:00
-- url     : https://prove2.me/theorems/2ecfe3e1-e17a-58bc-bc69-20a08f4e83f7
-- title:
--   Switch Restart Mark Laws
-- statement:
--   Switch Restart Mark Laws. Exact supporting result for the fixed-barrier regime-switching restart and discounted continuation.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem Mata2024.Bridges.switchRestartMarkLaws {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E] [MeasurableSpace E]
    (S : SwitchingModel E Ω) (hS : IsMAP S) (i j : E) (hij : i ≠ j) :
    let A := {a : ℕ×E×E // a.2.1 ≠ a.2.2}
    let H := S.mark (0,i,j)
    let M (ω : Ω) (a : A) := S.mark (a.val.1+1,a.val.2.1,a.val.2.2) ω
    IndepFun H M (S.Pmap i) ∧
      (S.Pmap i).map H = S.jumpLaw i j ∧
      (S.Pmap i).map M = (S.Pmap j).map (fun ω (a : A) => S.mark a.val ω) := by sorry
