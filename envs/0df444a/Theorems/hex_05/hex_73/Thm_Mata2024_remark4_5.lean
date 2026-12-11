-- Prove2me | Theorems.hex_05.hex_73.Thm_Mata2024_remark4_5
-- name    : Mata2024.remark4_5
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-04T13:23:43.608863+00:00
-- url     : https://prove2.me/theorems/0573837e-7939-5fa8-af71-0c0a921db49f
-- title:
--   Remark 4.5: optimal single-step barrier and invariance
-- statement:
--   The maximising operator preserves the continuation class. For each input in that class its one-step optimisation is attained by an eligible vector of barriers.
-- source:
--   Mata López et al. (2024), arXiv:2306.12374v2, Remark 4.5.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

namespace Mata2024

theorem remark4_5 {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E] [MeasurableSpace E]
    (S : SwitchingModel E Ω) (hS : SwitchStanding S) (β : ℝ) (hβ : 1 < β) (f : ℝ → E → ℝ) (hf : Dspace S β f) :
  Dspace S β (Gamma S β f) ∧
    ∃ b : E → ℝ, Barriers S b ∧ ∀ x ≥ 0, ∀ i, Gamma S β f x i = Tb S β b f x i := by
  sorry

end Mata2024
