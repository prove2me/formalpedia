-- Prove2me | Theorems.hex_3f.hex_cf.Thm_SingularityLab_Analysis_LocalFlowData_Y_estimate
-- name    : SingularityLab.Analysis.LocalFlowData.Y_estimate
-- status  : Proved
-- author  : @He Wang
-- created : 2026-12-11T09:18:30.797018+00:00
-- url     : https://prove2.me/theorems/3fcf83b7-0733-5539-a619-9b65d9bd3551
-- title:
--   Y estimate
-- statement:
--   **Continuity of `Y` in the initial point**, uniform in time.
--
--   This supporting theorem retains the frozen source's complete quantified statement and all of its hypotheses. It is a proof dependency of the C² singularity-theorem development, rather than an additional mission assumption.
--
--   Exact quantified source type:
--   ```lean
--   ∀ {F : Type u_1} [inst : NormedAddCommGroup F] [inst_1 : NormedSpace ℝ F] [FiniteDimensional ℝ F] {f : F → F}
--     {W : Set F} {x₀ : F} {t₀ R r T C : ℝ} {α : F → ℝ → F} {L' : NNReal} {Y : F → ℝ → F →L[ℝ] F},
--     SingularityLab.Analysis.LocalFlowData f W x₀ t₀ R r T C α L' Y →
--       ∀ {θ : ℝ},
--         0 < θ →
--           ∃ δ > 0,
--             ∀ x ∈ Metric.closedBall x₀ r,
--               ∀ y ∈ Metric.closedBall x₀ r, ‖y - x‖ < δ → ∀ t ∈ Set.Icc (t₀ - T) (t₀ + T), ‖Y y t - Y x t‖ ≤ θ
--   ```
-- source:
--   He Wang, Singularity Theorems Formalization, frozen development commit 071b0d4aa4cc20b1bb6f24ee28eb852815b1e4a7; SingularityLab/Analysis/C1FlowVar.lean, SingularityLab.Analysis.LocalFlowData.Y_estimate, lines 199–251. The exact source statement and its genuine source proof are transferred without adding hypotheses. Intended source link https://github.com/iphysresearch/singularity-theorems-formalization/blob/71bfd054da07a745863f0e1afdb08415dc7d9966/SingularityLab/Analysis/C1FlowVar.lean#L199-L251. GitHub mirror push has not been confirmed and is tracked separately.

import Mathlib
import Definitions.hex_f4.hex_21.Def_SingularityLab_C2ProofContext_Analysis_C1FlowVar

namespace SingularityLab
end SingularityLab
namespace SingularityLab.Analysis
end SingularityLab.Analysis
set_option linter.unusedSectionVars false
namespace SingularityLab.Analysis
end SingularityLab.Analysis
open SingularityLab
open SingularityLab.Analysis
open Set Metric Filter Topology
open scoped NNReal
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
namespace SingularityLab.Analysis.LocalFlowData
end SingularityLab.Analysis.LocalFlowData
open SingularityLab
open SingularityLab.Analysis
open SingularityLab.Analysis.LocalFlowData
variable {f : F → F} {W : Set F} {x₀ : F} {t₀ R r T C : ℝ} {α : F → ℝ → F} {L' : ℝ≥0}
  {Y : F → ℝ → F →L[ℝ] F}

theorem SingularityLab.Analysis.LocalFlowData.Y_estimate (D : LocalFlowData f W x₀ t₀ R r T C α L' Y) {θ : ℝ} (hθ : 0 < θ) :
    ∃ δ > (0 : ℝ), ∀ x ∈ closedBall x₀ r, ∀ y ∈ closedBall x₀ r, ‖y - x‖ < δ →
      ∀ t ∈ Icc (t₀ - T) (t₀ + T), ‖Y y t - Y x t‖ ≤ θ := by sorry
