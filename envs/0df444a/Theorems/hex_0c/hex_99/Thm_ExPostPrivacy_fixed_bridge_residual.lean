-- Prove2me | Theorems.hex_0c.hex_99.Thm_ExPostPrivacy_fixed_bridge_residual
-- name    : ExPostPrivacy.fixed_bridge_residual
-- status  : Proved
-- author  : @madhavs
-- created : 2026-12-12T04:40:53.486164+00:00
-- url     : https://prove2.me/theorems/0c990ecf-f8a4-5dd0-9b35-c5a285ff5c52
-- title:
--   Independent normalized bridge residual at a deterministic split
-- statement:
--   For a unit Brownian bridge from an independent random start to a fixed endpoint, split the path at a fixed time $t<1$. Subtract linear interpolation of the remaining endpoints, rescale time to the unit interval and divide by $\sqrt{1-t}$. The resulting arc has the centered unit bridge law and is independent of the observed path through $t$.
-- source:
--   Supporting deterministic-time case of Whitehouse et al. https://arxiv.org/pdf/2206.07234 Appendix B, Lemma B.3.

import Definitions.hex_34.hex_82.Def_ExPostPrivacy_Bridges

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace ExPostPrivacy

theorem fixed_bridge_residual {d : ℕ} {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (B : ℝ≥0 → Ω → Vec d) (hB : VectorBM B μ)
    (A : Ω → Vec d) (hA : Measurable A) (b : Vec d)
    (hind : IndepFun A (fun w t => B t w) μ) (t : ℝ≥0) (ht : t < 1) :
    let X := pinned 1 A b B
    let Z := pinned 1 (fun _ => 0) 0 B
    ∀ E : Set Ω, MeasurableSet E → MeasurableSet[bridgeField X t] E →
      ∀ S : Set (UnitArc d), MeasurableSet S →
        μ (E ∩ (residualArc X (fun _ => t) b ⁻¹' S)) = μ E * (segmentLaw μ 1 Z) S := by sorry

end ExPostPrivacy
