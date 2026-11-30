-- Prove2me | Theorems.hex_47.hex_be.Thm_GlobalTheory_T_hahnSeries_commonDenominator_eq_monomial_mul_powerSeries
-- name    : GlobalTheory.T.hahnSeries_commonDenominator_eq_monomial_mul_powerSeries
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T11:57:08.895877+00:00
-- url     : https://prove2.me/theorems/47be0659-755e-42bd-b207-7eeadd47b5e0
-- title:
--   T: hahn Series common Denominator eq monomial mul power Series
-- statement:
--   The T construction uses the hahn Series common Denominator eq monomial mul power Series property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HahnSeriesCommonDenominatorEqMonomialMulPowerSerStatement.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HahnSeriesCommonDenominatorEqMonomialMulPowerSerStatement.lean#L12-L13

import Mathlib
import Definitions.hex_43.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HahnSeriesCommonDenominatorEqMonomialMulPowerSer
import Definitions.hex_56.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ZetaActRefl
import Definitions.hex_72.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MemRingOfInR
import Definitions.hex_7b.hex_33.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModQPrin
import Definitions.hex_ee.hex_96.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModJTau
import Definitions.hex_e8.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HahnSeriesCommonDenominatorEqMonomialMulPowerSerStatement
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

theorem GlobalTheory.T.hahnSeries_commonDenominator_eq_monomial_mul_powerSeries : ∀ (Ω : Type) [Field Ω] (h : HahnSeries ℚ Ω), Den h → h ≠ 0 → ∃ (N : ℕ) (n₀ : ℤ) (a : ℕ → Ω), 0 < N ∧ a 0 ≠ 0 ∧ (∀ k : ℕ, h.coeff (((n₀ + k : ℤ) : ℚ) / N) = a k) ∧ ∀ r : ℚ, (∀ k : ℕ, r ≠ ((n₀ + k : ℤ) : ℚ) / N) → h.coeff r = 0 := by sorry
