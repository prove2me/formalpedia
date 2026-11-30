-- Prove2me | Theorems.hex_04.hex_8d.Thm_GlobalTheory_PadicTensorApprox_exists_tmul_integral
-- name    : GlobalTheory.PadicTensorApprox.exists_tmul_integral
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:38:41.418864+00:00
-- url     : https://prove2.me/theorems/048d9ba8-7bc5-45d9-929f-9dcf373a1637
-- title:
--   Padic Tensor Approx: exists tmul integral
-- statement:
--   The Padic Tensor Approx construction uses the exists tmul integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsApproxUnitPadicTensor.lean#L26-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsApproxUnitPadicTensor.lean#L26-L33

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

theorem GlobalTheory.PadicTensorApprox.exists_tmul_integral [FiniteDimensional ℚ E] (a : ℚ_[ℓ]) (c : E) :
    ∃ (a' : ℚ_[ℓ]) (c' : E), IsIntegral ℤ c' ∧ (a ⊗ₜ[ℚ] c : ℚ_[ℓ] ⊗[ℚ] E) = a' ⊗ₜ[ℚ] c' := by sorry
