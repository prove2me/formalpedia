-- Prove2me | Theorems.hex_48.hex_3d.Thm_GlobalTheory_IdealAt2_coeff_powerSeriesEvalTwoGroups_mem_ideal
-- name    : GlobalTheory.IdealAt2.coeff_powerSeriesEvalTwoGroups_mem_ideal
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T21:32:13.261216+00:00
-- url     : https://prove2.me/theorems/483d15ac-fb3d-541c-a377-87c7f75eb9d4
-- title:
--   Ideal At2: coeff power Series Eval Two Groups mem ideal
-- statement:
--   The Ideal At2 construction uses the coeff power Series Eval Two Groups mem ideal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoeffPowerSeriesEvalTwoGroupsMemIdeal.lean#L7-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoeffPowerSeriesEvalTwoGroupsMemIdeal.lean#L7-L18

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_a5.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffPowerSeriesEvalTwoGroupsMemIdeal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup
open GlobalTheory GlobalTheory.IdealAt2

theorem GlobalTheory.IdealAt2.coeff_powerSeriesEvalTwoGroups_mem_ideal : ∀ (R : Type) [CommRing R] (d : ℕ) (τ : Type) (I : Ideal R)
    (t : MvPowerSeries (Fin d ⊕ Fin d) R) (u v : Fin d → MvPowerSeries τ R),
    (∀ i, constantCoeff (u i) = 0) → (∀ i, constantCoeff (v i) = 0) →
    (∀ α, coeff α t ∈ I) → ∀ α, coeff α (at2 t u v) ∈ I := by sorry
