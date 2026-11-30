-- Prove2me | solution 1 for GlobalTheory.ThAdd.unit_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T12:18:00.886237+00:00
-- url     : https://prove2.me/submissions/0d3844c7-7115-40db-9d69-df5adbe4778c

import Mathlib
import Definitions.hex_6c.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsRootOfIsAlgClosed
import Definitions.hex_ea.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EeProd
import Definitions.hex_15.hex_57.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaBasisLinearCombination

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped MatrixGroups
open GlobalTheory GlobalTheory.ThAdd
open GlobalTheory.KZ GlobalTheory.Glue
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω]
namespace GlobalTheory.ThAdd
theorem _root_.solution (A : ValuationSubring Ω) (x : Ω) (hx : x ∈ A) : (x ≠ 0 ∧ x⁻¹ ∈ A) ↔ A.valuation x = 1 := by
  constructor
  · rintro ⟨h0, hi⟩
    have h1 := (A.valuation_le_one_iff x).2 hx
    have h2 := (A.valuation_le_one_iff _).2 hi
    rw [map_inv₀] at h2
    have hv : A.valuation x ≠ 0 := by simpa using h0
    have : 1 ≤ A.valuation x := by
      by_contra hc; push_neg at hc
      have := one_lt_inv₀ (zero_lt_iff.2 hv) |>.2 hc
      exact absurd h2 (not_le.2 this)
    exact le_antisymm h1 this
  · intro h
    have h0 : x ≠ 0 := by rintro rfl; simp at h
    refine ⟨h0, (A.valuation_le_one_iff _).1 ?_⟩
    rw [map_inv₀, h, inv_one]
end GlobalTheory.ThAdd
