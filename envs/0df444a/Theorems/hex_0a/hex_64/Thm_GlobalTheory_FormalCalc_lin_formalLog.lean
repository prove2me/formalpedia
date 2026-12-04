-- Prove2me | Theorems.hex_0a.hex_64.Thm_GlobalTheory_FormalCalc_lin_formalLog
-- name    : GlobalTheory.FormalCalc.lin_formalLog
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T01:59:50.934476+00:00
-- url     : https://prove2.me/theorems/0a649734-209a-518c-b886-fa84faf68621
-- title:
--   Formal Calc: lin formal Log
-- statement:
--   The Formal Calc construction uses the lin formal Log property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PowerSeriesLinearCoefficientsMvPowerSeriesFormal.lean#L8-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PowerSeriesLinearCoefficientsMvPowerSeriesFormal.lean#L8-L14

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_38.hex_01.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_FormalExpMulFormalExpNeg
import Definitions.hex_25.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowerSeriesLinearCoefficientsMvPowerSeriesFormal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat GlobalTheory.FormalCalc
open GlobalTheory GlobalTheory.FormalCalc

theorem GlobalTheory.FormalCalc.lin_formalLog (Q : Type) [CommRing Q] [Algebra ℚ Q] (d : ℕ) (g : MvPowerSeries (Fin d) Q) :
    constantCoeff g = 1 → ∀ i, lin (formalLog g) i = lin g i := by sorry
