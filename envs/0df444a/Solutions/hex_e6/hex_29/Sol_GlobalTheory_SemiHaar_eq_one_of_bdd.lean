-- Prove2me | solution 1 for GlobalTheory.SemiHaar.eq_one_of_bdd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T20:55:44.479648+00:00
-- url     : https://prove2.me/submissions/8714d806-c38f-49c7-9bcb-571b117d1ce6

import Mathlib
import Definitions.hex_1b.hex_34.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_WittSmallGroupEmbeddingMemPointwiseStabilizerIso
import Definitions.hex_eb.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SemiMeasIsMulLeftInvariant
import Definitions.hex_ac.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SemiMeasFiniteOnCompactsAndOpenPos
import Definitions.hex_9e.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_EqSemiMeasOfCovolOne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Function GlobalTheory.MixPer
open scoped Pointwise NNReal ENNReal
noncomputable section
open GlobalTheory GlobalTheory.SemiHaar
namespace GlobalTheory.SemiHaar
theorem _root_.solution {H : Type} [Group H] (χ : H →* ℝ≥0) (B : ℝ≥0) (hB : ∀ h, χ h ≤ B) (h : H) : χ h = 1 := by
  have h1 : ∀ h, χ h ≤ 1 := fun h => by
    by_contra hh
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt B (not_le.1 hh)
    exact absurd (hB (h ^ k)) (by rw [map_pow]; exact not_le.2 hk)
  refine le_antisymm (h1 h) ?_
  calc (1 : ℝ≥0) = χ h * χ h⁻¹ := by rw [← map_mul, mul_inv_cancel, map_one]
    _ ≤ χ h * 1 := by gcongr; exact h1 _
    _ = χ h := mul_one _
end GlobalTheory.SemiHaar
