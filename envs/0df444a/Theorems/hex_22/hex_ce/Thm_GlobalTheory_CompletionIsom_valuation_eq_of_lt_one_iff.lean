-- Prove2me | Theorems.hex_22.hex_ce.Thm_GlobalTheory_CompletionIsom_valuation_eq_of_lt_one_iff
-- name    : GlobalTheory.CompletionIsom.valuation_eq_of_lt_one_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T01:19:49.088486+00:00
-- url     : https://prove2.me/theorems/22ced2ea-2372-58b4-918a-4394d151b3a2
-- title:
--   Completion Isom: valuation eq of lt one iff
-- statement:
--   The Completion Isom construction uses the valuation eq of lt one iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ValuedMapEqOfContinuousCompletionIsoExtending.lean#L9-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ValuedMapEqOfContinuousCompletionIsoExtending.lean#L9-L49

import Mathlib
import Definitions.hex_67.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsParahoricTypeVectorAtConjugatePlace
import Definitions.hex_33.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ValuedMapEqOfContinuousCompletionIsoExtending
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.CompletionIsom
open WithZero

theorem GlobalTheory.CompletionIsom.valuation_eq_of_lt_one_iff {K : Type} [Field K] (v v' : Valuation K (WithZero (Multiplicative ℤ)))
    (h : ∀ y, v y < 1 ↔ v' y < 1) (π : K) (hπ : v π = exp (-1)) (y₀ : K) (hy₀ : v' y₀ = exp (-1)) :
    ∀ y, v' y = v y := by sorry
