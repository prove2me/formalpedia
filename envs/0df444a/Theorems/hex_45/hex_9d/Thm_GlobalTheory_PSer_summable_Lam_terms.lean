-- Prove2me | Theorems.hex_45.hex_9d.Thm_GlobalTheory_PSer_summable_Lam_terms
-- name    : GlobalTheory.PSer.summable_Lam_terms
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T06:21:52.779491+00:00
-- url     : https://prove2.me/theorems/459d5af8-e90b-5d75-a618-39b6baa6529a
-- title:
--   PSer: summable Lam terms
-- statement:
--   The PSer construction uses the summable Lam terms property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SumMulUntiltFrobeniusDoubleSeriesEqZero.lean#L12-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SumMulUntiltFrobeniusDoubleSeriesEqZero.lean#L12-L25

import Mathlib
import Definitions.hex_db.hex_37.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ImportsAlt
import Definitions.hex_20.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UntiltFrobeniusLaurentSeriesHasSumBoundFrobenius
import Definitions.hex_85.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SumMulUntiltFrobeniusDoubleSeriesEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.Per GlobalTheory.PSer Filter Topology
open scoped Formalism.Per
open GlobalTheory GlobalTheory.PSer

theorem GlobalTheory.PSer.summable_Lam_terms (l : ℕ) [Fact l.Prime] (h i : ℕ) (y : ℕ → Fl l) (ρ : ℝ)
    (hh : 1 ≤ h) (hρ : ρ < 1) (hy : ∀ k, ‖sh (y k)‖ ≤ ρ) :
    Summable fun k : ℕ => (l : ℂ_[l]) ^ k * lam h i (y k) := by sorry
