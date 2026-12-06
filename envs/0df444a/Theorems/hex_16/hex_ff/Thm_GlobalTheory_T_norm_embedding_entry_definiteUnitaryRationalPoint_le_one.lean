-- Prove2me | Theorems.hex_16.hex_ff.Thm_GlobalTheory_T_norm_embedding_entry_definiteUnitaryRationalPoint_le_one
-- name    : GlobalTheory.T.norm_embedding_entry_definiteUnitaryRationalPoint_le_one
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-05T20:08:07.068763+00:00
-- url     : https://prove2.me/theorems/16ffa3dc-e16e-5f1c-a3da-fb79aac89327
-- title:
--   T: norm embedding entry definite Unitary Rational Point le one
-- statement:
--   The T construction uses the norm embedding entry definite Unitary Rational Point le one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormEmbeddingEntryDefiniteUnitaryRationalPointLeStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormEmbeddingEntryDefiniteUnitaryRationalPointLeStatement.lean#L10-L11

import Mathlib
import Definitions.hex_d4.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormEmbeddingEntryDefiniteUnitaryRationalPointLe
import Definitions.hex_20.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KernSum
import Definitions.hex_5c.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DefiniteUnitaryFinitePartMulInjectiveRange
import Definitions.hex_18.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormEmbeddingEntryDefiniteUnitaryRationalPointLeStatement
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.norm_embedding_entry_definiteUnitaryRationalPoint_le_one : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) (γ : UE E n) (τ : E →+* ℂ) (i j : Fin n), ‖τ ((γ : GL (Fin n) E).val i j)‖ ≤ 1 := by sorry
