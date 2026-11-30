-- Prove2me | Theorems.hex_28.hex_2e.Thm_GlobalTheory_FN_hs_uniq
-- name    : GlobalTheory.FN.hs_uniq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:31:44.07699+00:00
-- url     : https://prove2.me/theorems/282ee666-e578-49fd-8db5-479f2fb58a58
-- title:
--   FN: hs uniq
-- statement:
--   The FN construction uses the hs uniq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HahnSeriesEqOfQExpansionSumAboveEventuallyEq.lean#L16-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HahnSeriesEqOfQExpansionSumAboveEventuallyEq.lean#L16-L33

import Mathlib
import Definitions.hex_56.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ZetaActRefl
import Definitions.hex_72.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MemRingOfInR
import Definitions.hex_7b.hex_33.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModQPrin
import Definitions.hex_ee.hex_96.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModJTau
import Definitions.hex_a6.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HasCommonExponentDenominatorRingOperationsStatement
import Definitions.hex_05.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HasQExpansionSumAboveBasicPropertiesStatement
import Definitions.hex_1d.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FnHasSumNeZeroStatement
import Definitions.hex_5e.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HahnSeriesEqOfQExpansionSumAboveEventuallyEq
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
open GlobalTheory GlobalTheory.FN

theorem GlobalTheory.FN.hs_uniq : ∀ (Ω : Type) [Field Ω] (ε : Ω →+* ℂ) (C C' C'' : ℝ) (φ φ' : ℂ → ℂ) (h h' : HahnSeries ℚ Ω),
    Den h → Den h' → HS ε C φ h → HS ε C' φ' h' → (∀ z : ℂ, C'' < z.im → φ z = φ' z) → h = h' := by sorry
