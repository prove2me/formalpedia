-- Prove2me | Theorems.hex_30.hex_03.Thm_Mata2024_gamma_contraction
-- name    : Mata2024.gamma_contraction
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-04T13:23:54.759911+00:00
-- url     : https://prove2.me/theorems/3003be43-3b44-523e-8691-0a11f060b955
-- title:
--   Support: contraction and monotonicity of maximisation
-- statement:
--   The maximising operator is order preserving on the continuation class and contracts finite uniform differences by the same factor as fixed-policy evaluation.
-- source:
--   Mata López et al. (2024), arXiv:2306.12374v2, Proof of Proposition 4.4.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

namespace Mata2024

theorem gamma_contraction {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E] [MeasurableSpace E]
    (S : SwitchingModel E Ω) (hS : SwitchStanding S) (β : ℝ) (hβ : 1 < β) :
  (∀ f h : ℝ → E → ℝ, Dspace S β f → Dspace S β h →
      (∀ x ≥ 0, ∀ i, f x i ≤ h x i) → ∀ x ≥ 0, ∀ i, Gamma S β f x i ≤ Gamma S β h x i) ∧
    ∀ f h : ℝ → E → ℝ, Dspace S β f → Dspace S β h → supDist f h < ⊤ →
      supDist (Gamma S β f) (Gamma S β h) ≤ ENNReal.ofReal (K S)*supDist f h := by
  sorry

end Mata2024
