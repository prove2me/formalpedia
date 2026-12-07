-- Prove2me | Theorems.hex_15.hex_f5.Thm_GlobalTheory_PSerExist_exists_zeros
-- name    : GlobalTheory.PSerExist.exists_zeros
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:00:05.973616+00:00
-- url     : https://prove2.me/theorems/15f56584-e0a2-502e-be04-f588bf77fde6
-- title:
--   PSer Exist: exists zeros
-- statement:
--   The PSer Exist construction uses the exists zeros property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsTiltZerosUntiltFrobeniusDoubleSeries.lean#L19-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsTiltZerosUntiltFrobeniusDoubleSeries.lean#L19-L54

import Mathlib
import Definitions.hex_db.hex_37.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ImportsAlt
import Definitions.hex_50.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UntiltFrobeniusDoubleSeriesHasSumAndNormBoundsStatement
import Definitions.hex_8d.hex_86.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UntiltFrobeniusSeriesOntoAndIndependentZerosStatement
import Definitions.hex_f9.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UntiltFrobeniusSeriesLinearIndependentOfFirstTerStatement
import Definitions.hex_9b.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LiftHasSumZeroOfSurjectiveModPrimeStatement
import Definitions.hex_95.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsTiltZerosUntiltFrobeniusDoubleSeries
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.Per GlobalTheory.PSer
open scoped Formalism.Per
open GlobalTheory GlobalTheory.PSerExist

theorem GlobalTheory.PSerExist.exists_zeros (l : ℕ) [Fact l.Prime] (h : ℕ) (μ : Fin h → ℂ_[l]) (hh : 2 ≤ h) (hμ : μ ≠ 0) :
    ∃ y : Fin h → ℕ → Fl l, (∀ a k, ‖sh (y a k)‖ ≤ ‖(l : ℂ_[l])‖) ∧
      (∀ a, ∑ i : Fin h, μ i * abelian₂ h i (y a) = 0) ∧
      ∀ c : Fin h → ℚ_[l], (∀ j : ℕ, j < 2 → ∑ a, algebraMap ℚ_[l] ℂ_[l] (c a) * abelian₂ h j (y a) = 0) →
        c = 0 := by sorry
