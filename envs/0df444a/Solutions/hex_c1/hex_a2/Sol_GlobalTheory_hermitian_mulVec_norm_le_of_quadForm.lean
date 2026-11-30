-- Prove2me | solution 1 for GlobalTheory.hermitian_mulVec_norm_le_of_quadForm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T13:49:01.836895+00:00
-- url     : https://prove2.me/submissions/922b933f-f1e0-4f54-b499-193f51c935ed

import Mathlib
import Definitions.hex_bc.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WirtConst
import Definitions.hex_89.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianBoundedFormMulVecBound
import Theorems.hex_54.hex_a1.Thm_GlobalTheory_HermOpBound_mulVec_norm_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.MatDeriv
open scoped Topology
namespace GlobalTheory
theorem _root_.solution : ∀ {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (c : ℝ), M.IsHermitian → (∀ v : Fin n → ℂ, 0 ≤ (star v ⬝ᵥ M *ᵥ v).re ∧ (star v ⬝ᵥ M *ᵥ v).re ≤ c * ‖v‖ ^ 2) → ∀ x : Fin n → ℂ, ‖M *ᵥ x‖ ≤ 4 * n * c * ‖x‖ :=
  fun M c hM hQ x => GlobalTheory.HermOpBound.mulVec_norm_le M c hM hQ x
end GlobalTheory
