-- Prove2me | Theorems.hex_19.hex_71.Thm_SingularityLab_Analysis_LocalFlowData_hasFDerivAt_joint
-- name    : SingularityLab.Analysis.LocalFlowData.hasFDerivAt_joint
-- status  : Proved
-- author  : @He Wang
-- created : 2026-12-11T09:19:38.180905+00:00
-- url     : https://prove2.me/theorems/1971d0c3-0cb1-53c0-a305-fc4e56c4429d
-- title:
--   hasFDerivAt joint
-- statement:
--   **Joint derivative** `DΦ(t,x)(δ,h) = δ • f(α x t) + Y x t h` at interior points.
--
--   This supporting theorem retains the frozen source's complete quantified statement and all of its hypotheses. It is a proof dependency of the C² singularity-theorem development, rather than an additional mission assumption.
--
--   Exact quantified source type:
--   ```lean
--   ∀ {F : Type u_1} [inst : NormedAddCommGroup F] [inst_1 : NormedSpace ℝ F] [FiniteDimensional ℝ F] {f : F → F}
--     {W : Set F} {x₀ : F} {t₀ R r T C : ℝ} {α : F → ℝ → F} {L' : NNReal} {Y : F → ℝ → F →L[ℝ] F},
--     SingularityLab.Analysis.LocalFlowData f W x₀ t₀ R r T C α L' Y →
--       ∀ {t : ℝ} {x : F},
--         t ∈ Set.Ioo (t₀ - T) (t₀ + T) →
--           x ∈ Metric.ball x₀ r →
--             HasFDerivAt (fun p => α p.2 p.1)
--               ((ContinuousLinearMap.fst ℝ ℝ F).smulRight (f (α x t)) + Y x t ∘SL ContinuousLinearMap.snd ℝ ℝ F) (t, x)
--   ```
-- source:
--   He Wang, Singularity Theorems Formalization, frozen development commit 071b0d4aa4cc20b1bb6f24ee28eb852815b1e4a7; SingularityLab/Analysis/C1Flow.lean, SingularityLab.Analysis.LocalFlowData.hasFDerivAt_joint, lines 79–149. The exact source statement and its genuine source proof are transferred without adding hypotheses. Intended source link https://github.com/iphysresearch/singularity-theorems-formalization/blob/71bfd054da07a745863f0e1afdb08415dc7d9966/SingularityLab/Analysis/C1Flow.lean#L79-L149. GitHub mirror push has not been confirmed and is tracked separately.

import Mathlib
import Definitions.hex_f4.hex_21.Def_SingularityLab_C2ProofContext_Analysis_C1FlowVar

namespace SingularityLab
end SingularityLab
namespace SingularityLab.Analysis
end SingularityLab.Analysis
namespace SingularityLab.Analysis.LocalFlowData
end SingularityLab.Analysis.LocalFlowData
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

theorem SingularityLab.Analysis.LocalFlowData.hasFDerivAt_joint (D : LocalFlowData f W x₀ t₀ R r T C α L' Y) {t : ℝ} {x : F}
    (ht : t ∈ Ioo (t₀ - T) (t₀ + T)) (hx : x ∈ ball x₀ r) :
    HasFDerivAt (fun p : ℝ × F => α p.2 p.1)
      ((ContinuousLinearMap.fst ℝ ℝ F).smulRight (f (α x t)) +
        (Y x t).comp (ContinuousLinearMap.snd ℝ ℝ F)) (t, x) := by sorry
