-- Prove2me | Theorems.hex_27.hex_3b.Thm_GlobalTheory_T_exists_padic_pow_mul_mem_tensorUnramifiedIntegers
-- name    : GlobalTheory.T.exists_padic_pow_mul_mem_tensorUnramifiedIntegers
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:35:45.599242+00:00
-- url     : https://prove2.me/theorems/273b5c07-9bca-4bda-9ef1-5a2f8caf8493
-- title:
--   T: exists padic pow mul mem tensor Unramified Integers
-- statement:
--   The T construction uses the exists padic pow mul mem tensor Unramified Integers property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPadicPowMulMemTensorUnramifiedIntegersStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPadicPowMulMemTensorUnramifiedIntegersStatement.lean#L9-L10

import Mathlib
import Definitions.hex_a8.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPadicPowMulMemTensorUnramifiedIntegers
import Mathlib
import Definitions.hex_f3.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRootSelectionUnitaryRankOne
import Definitions.hex_4b.hex_6a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MapInclKMemTwCentResOne
import Definitions.hex_b9.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPadicPowMulMemTensorUnramifiedIntegersStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount
open scoped TensorProduct Classical
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_padic_pow_mul_mem_tensorUnramifiedIntegers : ∀ (p : ℕ) [Fact p.Prime] (K : IntermediateField ℚ_[p] (PadicAlgCl p)) (r : ℕ) (x : KQ p K r), ∃ k : ℕ, (p : KQ p K r) ^ k * x ∈ intKQ p K r := by sorry
