-- Prove2me | Theorems.hex_21.hex_87.Thm_GlobalTheory_T_smul_regular_tensor_of_quotient_flat
-- name    : GlobalTheory.T.smul_regular_tensor_of_quotient_flat
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T01:37:06.367434+00:00
-- url     : https://prove2.me/theorems/21870f33-28a7-5d6a-9e3d-6cfc76cb0990
-- title:
--   T: smul regular tensor of quotient flat
-- statement:
--   The T construction uses the smul regular tensor of quotient flat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmulRegularTensorOfQuotientFlatStatement.lean#L6-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmulRegularTensorOfQuotientFlatStatement.lean#L6-L9

import Mathlib
import Definitions.hex_e2.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmulRegularTensorOfQuotientFlat
import Mathlib
import Definitions.hex_01.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmulRegularTensorOfQuotientFlatStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.smul_regular_tensor_of_quotient_flat : ∀ (A : Type) [CommRing A] (f : A) (M : Type) [AddCommGroup M] [Module A M],
  IsSMulRegular M f → Module.Flat (A ⧸ Ideal.span {f}) (TensorProduct A (A ⧸ Ideal.span {f}) M) →
  ∀ (N : Type) [AddCommGroup N] [Module A N], IsSMulRegular N f → IsSMulRegular (TensorProduct A N M) f := by sorry
