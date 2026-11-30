-- Prove2me | Theorems.hex_28.hex_02.Thm_GlobalTheory_CartanInt_HermChart_sum_norm_sq_herm_sub
-- name    : GlobalTheory.CartanInt.HermChart.sum_norm_sq_herm_sub
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T01:31:19.441208+00:00
-- url     : https://prove2.me/theorems/28025aae-4382-54de-bfa2-7f5be672a775
-- title:
--   Herm Chart: sum norm sq herm sub
-- statement:
--   The Herm Chart construction uses the sum norm sq herm sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsIsometricChartBlockHermitian.lean#L32-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsIsometricChartBlockHermitian.lean#L32-L44

import Mathlib
import Definitions.hex_cb.hex_22.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_StarMulOfMemKc
import Definitions.hex_21.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsometricChartBlockHermitian
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CartanInt GlobalTheory.CartanInt.HermChart
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.PolarU GlobalTheory.IndefiniteRowSideFullHecke.CartanCoshPower GlobalTheory.CartanInt Matrix MeasureTheory

theorem GlobalTheory.CartanInt.HermChart.sum_norm_sq_herm_sub {n : Type} [Fintype n] (S T : n → n → ℝ) :
    ∑ i, ∑ j, ‖herm S i j - herm T i j‖ ^ 2 = ∑ i, ∑ j, (S i j - T i j) ^ 2 := by sorry
