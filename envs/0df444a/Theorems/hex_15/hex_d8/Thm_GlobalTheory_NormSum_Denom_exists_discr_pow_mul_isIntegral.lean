-- Prove2me | Theorems.hex_15.hex_d8.Thm_GlobalTheory_NormSum_Denom_exists_discr_pow_mul_isIntegral
-- name    : GlobalTheory.NormSum.Denom.exists_discr_pow_mul_isIntegral
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T01:24:54.651443+00:00
-- url     : https://prove2.me/theorems/15d85521-9cb2-4a26-8fe2-dd5f590ba0e4
-- title:
--   Denom: exists discr pow mul is Integral
-- statement:
--   The Denom construction uses the exists discr pow mul is Integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/DerivationDenominatorsAndHostFieldSizes.lean#L69-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/DerivationDenominatorsAndHostFieldSizes.lean#L69-L101

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_2a.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DerivationDenominatorsAndHostFieldSizes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
open GlobalTheory GlobalTheory.NormSum GlobalTheory.NormSum.Denom
variable {E : Type} [Field E] [NumberField E]

theorem GlobalTheory.NormSum.Denom.exists_discr_pow_mul_isIntegral [IsGalois ℚ E] :
    ∃ h : ℕ, 0 < h ∧ ∀ x : E, InCodiff x →
      IsIntegral ℤ ((((discr E).natAbs : ℕ) : E) ^ h * x ^ (h * Module.finrank ℚ E)) := by sorry
