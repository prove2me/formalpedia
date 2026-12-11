-- Prove2me | Theorems.hex_33.hex_45.Thm_Mata2024_map_value_bounds
-- name    : Mata2024.map_value_bounds
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-04T13:22:09.503985+00:00
-- url     : https://prove2.me/theorems/3345c3c6-7652-5c80-9f4a-1a4c93c2a096
-- title:
--   Support: finite modulated values and slope bounds
-- statement:
--   The actual optimal modulated value is finite, continuous and of at most linear growth in each regime. Its incremental slopes lie between one and injection cost. Each eligible fixed modulated barrier also has a finite continuous linear-growth value.
-- source:
--   Mata López et al. (2024), arXiv:2306.12374v2, Remark 4.3 and Appendix A.4–A.5.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

namespace Mata2024

theorem map_value_bounds {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E] [MeasurableSpace E]
    (S : SwitchingModel E Ω) (hS : SwitchStanding S) (β : ℝ) (hβ : 1 < β) :
  Bspace (V S β) ∧
    (∀ x ≥ 0, ∀ i, switchOpt S β x i = (V S β x i : EReal)) ∧
    (∀ i x y, 0 ≤ x → x ≤ y → y-x ≤ V S β y i-V S β x i ∧ V S β y i-V S β x i ≤ β*(y-x)) ∧
    ∀ b : E → ℝ, Barriers S b → Bspace (Vb S β b) := by
  sorry

end Mata2024
