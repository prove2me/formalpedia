-- Prove2me | Theorems.hex_1d.hex_45.Thm_GlobalTheory_PMon_Gauss_teichmuller_root_unity_eq_unit
-- name    : GlobalTheory.PMon.Gauss.teichmuller_root_unity_eq_unit
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T06:19:45.806946+00:00
-- url     : https://prove2.me/theorems/1d4504b6-f85c-5fee-8dd8-b59ac50b5adb
-- title:
--   Gauss: teichmuller root unity eq unit
-- statement:
--   The Gauss construction uses the teichmuller root unity eq unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TeichmullerRootUnityEqUnit.lean#L53-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TeichmullerRootUnityEqUnit.lean#L53-L66

import Mathlib
import Definitions.hex_d7.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsGauss
import Definitions.hex_82.hex_98.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TeichmullerRootUnityEqUnit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PMon.Gauss
open scoped Formalism.Per
open GlobalTheory GlobalTheory.PMon GlobalTheory.PMon.Gauss

theorem GlobalTheory.PMon.Gauss.teichmuller_root_unity_eq_unit : ∀ (l : ℕ) [Fact l.Prime] (ζ : Formalism.Per.Fl l), ζ ^ l = ζ → ζ ≠ 0 →
    ∃ c : ℤ_[l], IsUnit c ∧ zc l c = tc l ζ := by sorry
