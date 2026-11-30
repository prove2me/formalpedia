-- Prove2me | Theorems.hex_10.hex_4b.Thm_GlobalTheory_T_dvr_exists_unit_pow_eq_mul_uniformizer
-- name    : GlobalTheory.T.dvr_exists_unit_pow_eq_mul_uniformizer
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T13:07:04.863325+00:00
-- url     : https://prove2.me/theorems/104bb0d4-f3db-47e1-8a53-12f6be182965
-- title:
--   T: dvr exists unit pow eq mul uniformizer
-- statement:
--   The T construction uses the dvr exists unit pow eq mul uniformizer property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DvrExistsUnitPowEqMulUniformizerStatement.lean#L5-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DvrExistsUnitPowEqMulUniformizerStatement.lean#L5-L10

import Mathlib
import Definitions.hex_4d.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DvrExistsUnitPowEqMulUniformizer
import Mathlib
import Definitions.hex_f7.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DvrExistsUnitPowEqMulUniformizerStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000

theorem GlobalTheory.T.dvr_exists_unit_pow_eq_mul_uniformizer : ∀ (T V : Type) [CommRing T] [IsDomain T] [IsDiscreteValuationRing T] [CommRing V] [IsDomain V]
    [IsDiscreteValuationRing V] [Algebra T V], Function.Injective (algebraMap T V) →
    ∀ (α : V) (ϖ u : T) (m k : ℕ), Irreducible ϖ → IsUnit u → 0 < k →
    α ^ (m * k) = algebraMap T V (u * ϖ ^ k) →
    ∃ γ : V, IsUnit γ ∧ α ^ m = γ * algebraMap T V ϖ ∧ γ ^ k = algebraMap T V u := by sorry
