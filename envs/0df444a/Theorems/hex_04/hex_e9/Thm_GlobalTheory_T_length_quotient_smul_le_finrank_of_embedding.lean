-- Prove2me | Theorems.hex_04.hex_e9.Thm_GlobalTheory_T_length_quotient_smul_le_finrank_of_embedding
-- name    : GlobalTheory.T.length_quotient_smul_le_finrank_of_embedding
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T13:08:15.447706+00:00
-- url     : https://prove2.me/theorems/04e96f66-d420-4028-8568-6ce3b425345e
-- title:
--   T: length quotient smul le finrank of embedding
-- statement:
--   The T construction uses the length quotient smul le finrank of embedding property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LengthQuotientSmulLeFinrankOfEmbeddingStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LengthQuotientSmulLeFinrankOfEmbeddingStatement.lean#L6-L7

import Mathlib
import Definitions.hex_4f.hex_17.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LengthQuotientSmulLeFinrankOfEmbedding
import Mathlib
import Definitions.hex_22.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LengthQuotientSmulLeFinrankOfEmbeddingStatement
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

theorem GlobalTheory.T.length_quotient_smul_le_finrank_of_embedding : ∀ (O K : Type) [CommRing O] [IsDomain O] [IsPrincipalIdealRing O] [Field K] [Algebra O K] [IsFractionRing O K] (W M : Type) [AddCommGroup W] [Module K W] [Module O W] [IsScalarTower O K W] [FiniteDimensional K W] [AddCommGroup M] [Module O M] (f : M →ₗ[O] W), Function.Injective f → ∀ a : O, Module.length O (M ⧸ LinearMap.range (a • (LinearMap.id : M →ₗ[O] M))) ≤ (Module.finrank K W : ℕ∞) * Module.length O (O ⧸ Ideal.span {a}) := by sorry
