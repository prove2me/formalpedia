-- Prove2me | Theorems.hex_3b.hex_74.Thm_OAI_TamingCompatibility_GeometricHilbert_hodgePositiveCurrentFamily_anti_cross_tendsto
-- name    : OAI.TamingCompatibility.GeometricHilbert.hodgePositiveCurrentFamily_anti_cross_tendsto
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-11T01:15:29.537197+00:00
-- url     : https://prove2.me/theorems/3b748fbb-8b8f-407b-82f8-6b3f62b877de
-- title:
--   OAI.TamingCompatibility.GeometricHilbert.hodgePositiveCurrentFamily_anti_cross_tendsto: intermediate lemma from OpenAI, Taming implies compatibility on four-manifolds
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.TamingCompatibility.taming_implies_compatibility`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *Taming implies compatibility on four-manifolds*, OpenAI Math Release, October 6, 2026, result family 342, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.TamingCompatibility.GeometricHilbert.hodgePositiveCurrentFamily_anti_cross_tendsto` of [lean/OAI/Geometry/TamingCompatibility/Hodge/HodgeSmoothLimit.lean](https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Geometry/TamingCompatibility/Hodge/HodgeSmoothLimit.lean) at commit 7ef5c0c, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.TamingCompatibility.GeometricHilbert`, with `open Bundle ManifoldForms ManifoldHodge ManifoldLocalization HodgeChart Set _root_.MeasureTheory Filter`, `open scoped Manifold ContDiff RealInnerProductSpace Topology`):
--
--   ```lean
--   lemma hodgePositiveCurrentFamily_anti_cross_tendsto
--       (g : ContMDiffRiemannianMetric Model ∞ Space (TangentSpace Model : X → Type))
--       (μ : Measure (MetricUnit g)) [IsFiniteMeasure μ] (a : PreL2 A J α hs ht true) :
--       Tendsto (fun r : ℝ => ⟪hodgePositiveCurrentFamily A J α hs ht D hD g μ r,
--         hodgeRegularization A J α hs ht r
--           (smoothL2 A J α hs ht true (preAntiProjection A J α hs ht a))⟫)
--         (𝓝[>] 0) (𝓝 0)
--   ```
--
--   **Definitions.** The statement is written with `OAI.TamingCompatibility.MetricUnit`, `OAI.TamingCompatibility.unitMeasurable` and `OAI.TamingCompatibility.ManifoldLocalization.FiniteCharts` (definitions bundle `OAIQ239Tc003` of this split); `OAI.TamingCompatibility.GeometricChart.Data.source` (definitions bundle `OAIQ239Tc011` of this split); `OAI.TamingCompatibility.GeometricHilbert.L2`, `OAI.TamingCompatibility.GeometricHilbert.PreL2`, `OAI.TamingCompatibility.GeometricHilbert.preL2Add`, `OAI.TamingCompatibility.GeometricHilbert.preL2Inner`, `OAI.TamingCompatibility.GeometricHilbert.preL2Module`, `OAI.TamingCompatibility.GeometricHilbert.preL2Normed` and `OAI.TamingCompatibility.GeometricHilbert.smoothL2` (definitions bundle `OAIQ239Tc014` of this split); `OAI.TamingCompatibility.HodgeChart.Data` (definitions bundle `OAIQ239Tc015` of this split); `OAI.TamingCompatibility.GeometricHilbert.preAntiProjection` (definitions bundle `OAIQ239Tc022` of this split); `OAI.TamingCompatibility.GeometricHilbert.hodgeRegularization` (definitions bundle `OAIQ239Tc027` of this split); `OAI.TamingCompatibility.GeometricHilbert.hodgePositiveCurrentFamily` (definitions bundle `OAIQ239Tc032` of this split); `OAI.TamingCompatibility.AlmostComplexStructure`, `OAI.TamingCompatibility.IsSmooth`, `OAI.TamingCompatibility.Model`, `OAI.TamingCompatibility.Space`, `OAI.TamingCompatibility.Tames` and `OAI.TamingCompatibility.TwoForm` (the published bundle `Def_TamingCompatibility`).
--
--   **Used by.** The proof of `OAI.TamingCompatibility.GeometricHilbert.GeometricNormalCharts.subprob_anti_cross_tendsto` of this split imports it.
-- source:
--   OpenAI, Taming implies compatibility on four-manifolds, OpenAI Math Release, October 6, 2026, https://github.com/openai/math (result family 342; paper: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/Taming-implies-compatibility-on-four-manifolds-October-6-2026/paper.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Geometry/TamingCompatibility/Hodge/HodgeSmoothLimit.lean (declaration OAI.TamingCompatibility.GeometricHilbert.hodgePositiveCurrentFamily_anti_cross_tendsto)

import Mathlib
import Definitions.hex_de.hex_87.Def_TamingCompatibility
import Definitions.hex_89.hex_7c.Def_OAIQ239Tc032

section

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
section

section
noncomputable section
namespace TamingCompatibility.GeometricHilbert
open Bundle ManifoldForms ManifoldHodge ManifoldLocalization HodgeChart Set _root_.MeasureTheory Filter
open scoped Manifold ContDiff RealInnerProductSpace Topology
variable {X : Type*} [TopologicalSpace X] [ChartedSpace Space X] [IsManifold Model ∞ X]
  [T2Space X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
variable (A : FiniteCharts X) (J : AlmostComplexStructure X) (α : TwoForm X)
  (hs : IsSmooth α) (ht : Tames α J)
  (D : ∀ p : A.centers, HodgeChart.Data J α ht p.val)
  (hD : ∀ p : A.centers, tsupport (A.partition p) ⊆ (D p).source)
attribute [local instance] unitMeasurable unitBorel

lemma hodgePositiveCurrentFamily_anti_cross_tendsto
    (g : ContMDiffRiemannianMetric Model ∞ Space (TangentSpace Model : X → Type))
    (μ : Measure (MetricUnit g)) [IsFiniteMeasure μ] (a : PreL2 A J α hs ht true) :
    Tendsto (fun r : ℝ => ⟪hodgePositiveCurrentFamily A J α hs ht D hD g μ r,
      hodgeRegularization A J α hs ht r
        (smoothL2 A J α hs ht true (preAntiProjection A J α hs ht a))⟫)
      (𝓝[>] 0) (𝓝 0) := by
  sorry

end TamingCompatibility.GeometricHilbert

end
end

end
end

end OAI
end
