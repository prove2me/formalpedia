-- Prove2me | Theorems.hex_31.hex_0c.Thm_GlobalTheory_T_exists_rat_idempotent_blockDiagPart_kills_span
-- name    : GlobalTheory.T.exists_rat_idempotent_blockDiagPart_kills_span
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T17:34:48.447621+00:00
-- url     : https://prove2.me/theorems/310c244b-d2a5-5009-8f76-51ddb73e8a8e
-- title:
--   T: exists rat idempotent block Diag Part kills span
-- statement:
--   The T construction uses the exists rat idempotent block Diag Part kills span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/ExistsRatIdempotentBlockDiagPartKillsSpanStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/ExistsRatIdempotentBlockDiagPartKillsSpanStatement.lean#L7-L8

import Mathlib
import Definitions.hex_f0.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsRatIdempotentBlockDiagPartKillsSpan
import Definitions.hex_92.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_AdelicPair
import Definitions.hex_a2.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsRatIdempotentBlockDiagPartKillsSpanStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.ClassFin
open scoped Kronecker ComplexOrder TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_rat_idempotent_blockDiagPart_kills_span : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (Γ : Set (Matrix ι ι ℂ)), IsPre Γ → ¬ SS Γ → ∃ e : Matrix ι ι ℚ, e * e = e ∧ (∀ g ∈ Γ, (1 - e.map (algebraMap ℚ ℂ)) * g * e.map (algebraMap ℚ ℂ) = 0) ∧ ∃ a ∈ Submodule.span ℂ Γ, a ≠ 0 ∧ blk e a = 0 := by sorry
