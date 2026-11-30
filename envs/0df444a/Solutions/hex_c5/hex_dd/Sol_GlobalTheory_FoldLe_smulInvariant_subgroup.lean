-- Prove2me | solution 1 for GlobalTheory.FoldLe.smulInvariant_subgroup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T10:04:18.927459+00:00
-- url     : https://prove2.me/submissions/0cdb99d8-fb10-460e-8d0d-3fafb8283fca

import Mathlib
import Definitions.hex_eb.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnfoldingFundamentalDomainIntegral

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped NNReal ENNReal
open MeasureTheory
open scoped Pointwise
open GlobalTheory GlobalTheory.FoldLe
namespace GlobalTheory.FoldLe
theorem _root_.solution {X : Type} [Group X] [MeasurableSpace X] (H : Subgroup X)
    (μ : Measure X) [μ.IsMulLeftInvariant] (hmul : ∀ g : X, Measurable (g * ·)) :
    SMulInvariantMeasure H X μ :=
  ⟨fun γ s hs => by
    show μ (((γ : X) * ·) ⁻¹' s) = μ s
    rw [← Measure.map_apply (hmul _) hs, map_mul_left_eq_self]⟩
end GlobalTheory.FoldLe
