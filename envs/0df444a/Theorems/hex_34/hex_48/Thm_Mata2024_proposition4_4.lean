-- Prove2me | Theorems.hex_34.hex_48.Thm_Mata2024_proposition4_4
-- name    : Mata2024.proposition4_4
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-04T13:24:32.696417+00:00
-- url     : https://prove2.me/theorems/344818cf-9cd3-5f08-961d-8787a713d030
-- title:
--   Proposition 4.4: convergence of bracket iteration
-- statement:
--   Iteration from lower and upper continuation-class brackets preserves the bracket. Its uniform width is bounded by initial width times the contraction factor to the iteration power. Both sequences converge uniformly in difference to the actual value, which belongs to the continuation class.
-- source:
--   Mata López et al. (2024), arXiv:2306.12374v2, Proposition 4.4.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

namespace Mata2024

theorem proposition4_4 {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E] [MeasurableSpace E]
    (S : SwitchingModel E Ω) (hS : SwitchStanding S) (β : ℝ) (hβ : 1 < β) (lo hi : ℝ → E → ℝ) (hl : Dspace S β lo) (hh : Dspace S β hi) (hd : supDist lo hi < ⊤) (hb : ∀ x ≥ 0, ∀ i, lo x i ≤ V S β x i ∧ V S β x i ≤ hi x i) :
  let l := fun n : ℕ => (Gamma S β)^[n] lo;
    let h := fun n : ℕ => (Gamma S β)^[n] hi;
    (∀ n x, 0 ≤ x → ∀ i, l n x i ≤ V S β x i ∧ V S β x i ≤ h n x i) ∧
    (∀ n, supDist (l n) (h n) ≤ (ENNReal.ofReal (K S))^n * supDist lo hi) ∧
    Tendsto (fun n => supDist (l n) (V S β)) atTop (𝓝 0) ∧
    Tendsto (fun n => supDist (h n) (V S β)) atTop (𝓝 0) ∧ Dspace S β (V S β) := by
  sorry

end Mata2024
