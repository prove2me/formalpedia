-- Prove2me | Theorems.hex_39.hex_71.Thm_GlobalTheory_MultiMahler_exists_measure_of_bounded_moments
-- name    : GlobalTheory.MultiMahler.exists_measure_of_bounded_moments
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T13:01:40.980863+00:00
-- url     : https://prove2.me/theorems/3971c555-30a9-43e5-b9a7-4aa3cc7f772a
-- title:
--   Multi Mahler: exists measure of bounded moments
-- statement:
--   The Multi Mahler construction uses the exists measure of bounded moments property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ExistsMeasureOfBoundedMoments.lean#L113-L171
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ExistsMeasureOfBoundedMoments.lean#L113-L171

import Mathlib
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_eb.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsMeasureOfBoundedMoments
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter
open scoped BigOperators Topology
open GlobalTheory GlobalTheory.MultiMahler
variable {q : ℕ} [Fact q.Prime]

theorem GlobalTheory.MultiMahler.exists_measure_of_bounded_moments :
    ∀ (q : ℕ) [Fact q.Prime] (g : ℕ) (c : (Fin g → ℕ) → ℂ_[q]), (∃ B : ℝ, ∀ n, ‖c n‖ ≤ B) →
      ∃ μ : C(Fin g → ℤ_[q], ℂ_[q]) →L[ℂ_[q]] ℂ_[q],
        (∀ B : ℝ, 0 ≤ B → (‖μ‖ ≤ B ↔ ∀ n, ‖c n‖ ≤ B)) ∧
        ∀ (f : Fin g → C(ℤ_[q], ℂ_[q])) (F : C(Fin g → ℤ_[q], ℂ_[q])),
          (∀ a, F a = ∏ i, f i (a i)) →
          HasSum (fun n : Fin g → ℕ => c n * ∏ i, (fwdDiff (1 : ℤ_[q]))^[n i] (f i) 0) (μ F) := by sorry
