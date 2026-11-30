-- Prove2me | Theorems.hex_19.hex_0b.Thm_GlobalTheory_PadicTensorApprox_pow_mul_tmul
-- name    : GlobalTheory.PadicTensorApprox.pow_mul_tmul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:37:59.94798+00:00
-- url     : https://prove2.me/theorems/190b4310-2843-4348-bf94-5211e86bc0de
-- title:
--   Padic Tensor Approx: pow mul tmul
-- statement:
--   The Padic Tensor Approx construction uses the pow mul tmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsApproxUnitPadicTensor.lean#L35-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsApproxUnitPadicTensor.lean#L35-L39

import Mathlib
import Definitions.hex_df.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsApproxUnitPadicTensor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Classical
open GlobalTheory GlobalTheory.PadicTensorApprox
variable {E : Type} [CommRing E] [Algebra ℚ E] {ℓ : ℕ} [Fact ℓ.Prime]

theorem GlobalTheory.PadicTensorApprox.pow_mul_tmul (N : ℕ) (a : ℚ_[ℓ]) (c : E) :
    (ℓ : ℚ_[ℓ] ⊗[ℚ] E) ^ N * (a ⊗ₜ[ℚ] c) = ((ℓ : ℚ_[ℓ]) ^ N * a) ⊗ₜ[ℚ] c := by sorry
