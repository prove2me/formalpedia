-- Prove2me | Theorems.hex_38.hex_41.Thm_GlobalTheory_T_fractionField_isAlgebraic_adjoin_jInvariant
-- name    : GlobalTheory.T.fractionField_isAlgebraic_adjoin_jInvariant
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T01:52:51.541318+00:00
-- url     : https://prove2.me/theorems/3841e5fa-20d8-49de-a2bc-f619408ba7f7
-- title:
--   T: fraction Field is Algebraic adjoin j Invariant
-- statement:
--   The T construction uses the fraction Field is Algebraic adjoin j Invariant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/FractionFieldIsAlgebraicAdjoinJInvariantStatement.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/FractionFieldIsAlgebraicAdjoinJInvariantStatement.lean#L12-L13

import Mathlib
import Definitions.hex_da.hex_18.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FractionFieldIsAlgebraicAdjoinJInvariant
import Definitions.hex_56.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ZetaActRefl
import Definitions.hex_72.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MemRingOfInR
import Definitions.hex_7b.hex_33.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModQPrin
import Definitions.hex_ee.hex_96.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModJTau
import Definitions.hex_01.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FractionFieldIsAlgebraicAdjoinJInvariantStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped UpperHalfPlane MatrixGroups ModularForm Manifold BigOperators
open GlobalTheory.QFam GlobalTheory.WpFam GlobalTheory.KZ GlobalTheory.FN
open ReciprocityTheory.ChartRestriction.L1 (DD jT IsMF)
open ModularForm (E₄ E₆)
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.fractionField_isAlgebraic_adjoin_jInvariant : ∀ (Ω : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (ε : Ω →+* ℂ) (T : Frac Ω ε) (a : GlobalTheory.FN.ring ε.range), (a : ℍ → ℂ) = jT → ∀ f : T.K, IsAlgebraic (IntermediateField.adjoin Ω {T.io a}) f := by sorry
