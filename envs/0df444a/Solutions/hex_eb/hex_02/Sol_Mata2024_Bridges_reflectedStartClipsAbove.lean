-- Prove2me | solution 1 for Mata2024.Bridges.reflectedStartClipsAbove
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:13:47.34584+00:00
-- url     : https://prove2.me/submissions/13c28eaa-bf6a-4720-bde2-46d77e3e2a5a

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_db.hex_7f.Thm_Noba2021_Bridges_runningSupForCadlag
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 mΩ} (M : Model P F) (b x : ℝ) (hx : b ≤ x) :
    ∀ᵐ ω ∂P, ∀ t, upper M b x t ω = upper M b b t ω := by
  filter_upwards [M.levy.cadlag_ae] with ω ho
  intro t
  have H := ((Noba2021.Bridges.runningSupForCadlag (fun u => M.X u ω) ho
    (congrFun M.levy.start_zero ω)).2.1 t).2
  simp only [upper,Kyprianou.Ch03.reflectedSup,sub_self]
  rw [max_eq_right H,max_eq_right ((sub_nonpos.mpr hx).trans H)]
