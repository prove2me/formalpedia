-- Prove2me | solution 1 for GlobalTheory.ThAdd.prim_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T12:23:53.64699+00:00
-- url     : https://prove2.me/submissions/de6978da-0476-4657-95cf-88e43cba1f4d

import Mathlib
import Definitions.hex_6c.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsRootOfIsAlgClosed
import Definitions.hex_ea.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EeProd
import Definitions.hex_15.hex_57.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaBasisLinearCombination
import Theorems.hex_cb.hex_ac.Thm_GlobalTheory_ThAdd_unit_iff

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
theorem _root_.solution (A : ValuationSubring Ω) (φ : HahnSeries ℚ Ω) :
    Prim A φ ↔ (∀ r, A.valuation (φ.coeff r) ≤ 1) ∧ ∃ r, A.valuation (φ.coeff r) = 1 := by
  constructor
  · rintro ⟨h1, r, h2⟩
    exact ⟨fun r => (A.valuation_le_one_iff _).2 (h1 r), r, (unit_iff A _ (h1 r)).1 h2⟩
  · rintro ⟨h1, r, h2⟩
    have h1' : ∀ r, φ.coeff r ∈ A := fun r => (A.valuation_le_one_iff _).1 (h1 r)
    exact ⟨h1', r, (unit_iff A _ (h1' r)).2 h2⟩
end GlobalTheory.ThAdd
