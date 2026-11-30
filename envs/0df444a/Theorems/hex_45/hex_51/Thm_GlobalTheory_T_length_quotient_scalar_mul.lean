-- Prove2me | Theorems.hex_45.hex_51.Thm_GlobalTheory_T_length_quotient_scalar_mul
-- name    : GlobalTheory.T.length_quotient_scalar_mul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:40:33.885932+00:00
-- url     : https://prove2.me/theorems/4551d7ab-8837-4201-80d4-a0d312bf6416
-- title:
--   T: length quotient scalar mul
-- statement:
--   The T construction uses the length quotient scalar mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LengthQuotientScalarMulStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LengthQuotientScalarMulStatement.lean#L6-L7

import Mathlib
import Definitions.hex_e6.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LengthQuotientScalarMul
import Mathlib
import Definitions.hex_a4.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LengthQuotientScalarMulStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Pointwise
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.length_quotient_scalar_mul : ∀ (O M : Type) [CommRing O] [Nontrivial O] [AddCommGroup M] [Module O M] [Module.Free O M] [Module.Finite O M] (a : O), Module.length O (M ⧸ LinearMap.range (a • (LinearMap.id : M →ₗ[O] M))) = (Module.finrank O M : ℕ∞) * Module.length O (O ⧸ Ideal.span {a}) := by sorry
