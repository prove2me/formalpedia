-- Prove2me | Theorems.hex_41.hex_5c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_FrobeniusBinomialReduction_binomPow_natCast
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.FrobeniusBinomialReduction.binomPow_natCast
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T10:58:30.960799+00:00
-- url     : https://prove2.me/theorems/415c9fa2-8f78-4bb8-a1fb-86ddd484399e
-- title:
--   Frobenius Binomial Reduction: binom Pow nat Cast
-- statement:
--   The Frobenius Binomial Reduction construction uses the binom Pow nat Cast property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/NonGaloisCusps/KernelCharacterDelta.lean#L90-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/NonGaloisCusps/KernelCharacterDelta.lean#L90-L93

import Mathlib
import Definitions.hex_5d.hex_49.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_PowerSeriesOneAddConstMulXMulInv
import Definitions.hex_5e.hex_44.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_KernelCharacterDelta
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.FrobeniusBinomialReduction
open GlobalTheory.PhiGam
open scoped LaurentSeries PowerSeries

theorem GlobalTheory.IndefiniteRowSideFullHecke.FrobeniusBinomialReduction.binomPow_natCast (k : Type) [Field k] (l : ℕ) [Fact l.Prime] [CharP k l] (m : ℕ) :
    binomPow k l (m : ℤ_[l]) = (1 + PowerSeries.X) ^ m := by sorry
