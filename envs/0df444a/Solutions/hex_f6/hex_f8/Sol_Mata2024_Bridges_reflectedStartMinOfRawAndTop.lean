-- Prove2me | solution 1 for Mata2024.Bridges.reflectedStartMinOfRawAndTop
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T19:49:22.822076+00:00
-- url     : https://prove2.me/submissions/726ee0ad-dfa3-4454-b610-3e8fe194ed9a

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 mΩ} (M : Model P F) (b x : ℝ) (hx : x ≤ b) :
    ∀ t ω, upper M b x t ω = min (x+M.X t ω) (upper M b b t ω) := by
  intro t ω
  unfold upper Kyprianou.Ch03.reflectedSup
  generalize LevyExtrema.SBA.runSup (fun s => M.X s ω) t = S
  generalize M.X t ω = X
  rcases le_total (b - x) S with h | h <;> rcases le_total 0 S with h' | h' <;>
    simp only [max_eq_left, max_eq_right, h, h', sub_self, min_def] <;>
    split_ifs <;> linarith
