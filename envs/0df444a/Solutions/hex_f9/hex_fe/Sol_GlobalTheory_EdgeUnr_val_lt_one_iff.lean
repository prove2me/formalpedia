-- Prove2me | solution 1 for GlobalTheory.EdgeUnr.val_lt_one_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T01:05:17.187798+00:00
-- url     : https://prove2.me/submissions/70707edf-9b9b-4dea-a1ed-80c38451d246

import Mathlib
import Definitions.hex_00.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CobOn
import Definitions.hex_05.hex_1d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFirstChernClassOfLineBundle
import Definitions.hex_46.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InertFixesRootOfUnitRatio
import Definitions.hex_46.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EdgeEqZeroOfInert

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.KEdge GlobalTheory.NeedB Polynomial
open GlobalTheory GlobalTheory.EdgeUnr
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]
namespace GlobalTheory.EdgeUnr
theorem _root_.solution (B : ValuationSubring Ω) (z : Ω) : B.valuation z < 1 ↔ z = 0 ∨ z⁻¹ ∉ B := by
  by_cases hz : z = 0
  · simp [hz]
  · simp only [hz, false_or, ← ValuationSubring.valuation_le_one_iff, map_inv₀, not_le]
    have : 0 < B.valuation z := by
      rw [zero_lt_iff]; exact (Valuation.ne_zero_iff _).mpr hz
    constructor
    · intro h; exact one_lt_inv₀ this |>.mpr h
    · intro h; exact (one_lt_inv₀ this).mp h
end GlobalTheory.EdgeUnr
