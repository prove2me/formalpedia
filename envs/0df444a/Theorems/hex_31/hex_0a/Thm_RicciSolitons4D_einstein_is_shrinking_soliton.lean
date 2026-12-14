-- Prove2me | Theorems.hex_31.hex_0a.Thm_RicciSolitons4D_einstein_is_shrinking_soliton
-- name    : RicciSolitons4D.einstein_is_shrinking_soliton
-- status  : Proved
-- author  : @LG
-- created : 2026-12-14T17:28:40.837877+00:00
-- url     : https://prove2.me/theorems/310a896d-9398-5449-993e-1a28a936201b
-- title:
--   Basic case — positive Einstein metric is a shrinking soliton
-- statement:
--   A compact Einstein 4-manifold with positive Einstein constant mu is a gradient shrinking Ricci soliton with constant (zero) potential: Hess 0 = 0 and Ric = mu g. The basic converse case.
-- source:
--   https://lefttosolve.com/p/aist-compact-4d-shrinking-ricci-solitons ; https://github.com/lefttosolve2/open-math-agents/blob/main/statements/aist-compact-4d-shrinking-ricci-solitons.lean

import Mathlib
import Definitions.hex_a3.hex_29.Def_RicciSolitons4D_Defs

namespace RicciSolitons4D

open Bundle
open scoped Bundle ContDiff Manifold

theorem einstein_is_shrinking_soliton
    (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
      [CompactSpace M] [ConnectedSpace M]
      [ChartedSpace Model4 M] [IsManifold (𝓘(ℝ, Model4)) ∞ M]
      [RiemannianBundle (fun (x : M) ↦ TangentSpace (𝓘(ℝ, Model4)) x)]
      [IsContMDiffRiemannianBundle (𝓘(ℝ, Model4)) ∞ Model4
        (fun (x : M) ↦ TangentSpace (𝓘(ℝ, Model4)) x)]
    (hE : IsEinstein M) (μ : ℝ) (hμ : 0 < μ)
    (hric : ∀ (p : M) (j k : Fin 4), ricciInChart M p j k (extChartAt (𝓘(ℝ, Model4)) p p) = μ * metricInChart M p (extChartAt (𝓘(ℝ, Model4)) p p) j k) :
    IsGradientShrinkingRicciSoliton M (fun _ => 0) μ := by sorry

end RicciSolitons4D
