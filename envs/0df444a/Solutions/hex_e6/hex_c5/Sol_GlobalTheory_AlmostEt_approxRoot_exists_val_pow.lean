-- Prove2me | solution 1 for GlobalTheory.AlmostEt.approxRoot_exists_val_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:15:30.479018+00:00
-- url     : https://prove2.me/submissions/4991a8f1-b73c-4d8f-b381-fac89c08f7dd

import Definitions.hex_22.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CosetTrace
import Definitions.hex_fb.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPthPowerScaleThinShell

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.AlmostEt
open scoped NNReal
open GlobalTheory GlobalTheory.AlmostEt
variable {L : Type} [Field L]
namespace GlobalTheory.AlmostEt
theorem _root_.solution {p : ℕ} {v : Valuation L ℝ≥0} {F : Subfield L}
    (hA : ApproxRoot p v F) {u : L} (hu : u ∈ F) (hu0 : u ≠ 0) :
    ∃ w ∈ F, v w ^ p = v u := by
  obtain ⟨θ, hθ, h⟩ := hA
  obtain ⟨w, hw, hle⟩ := h u hu
  have hvu : 0 < v u := pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff v).mpr hu0)
  have hlt : v (w ^ p - u) < v u := by
    rw [Valuation.map_sub_swap]
    exact lt_of_le_of_lt hle (mul_lt_of_lt_one_left hvu hθ)
  refine ⟨w, hw, ?_⟩
  rw [← map_pow]
  exact Valuation.map_eq_of_sub_lt v hlt
end GlobalTheory.AlmostEt
