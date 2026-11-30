-- Prove2me | Theorems.hex_0d.hex_d3.Thm_GlobalTheory_ZeroDensityMult_log_le
-- name    : GlobalTheory.ZeroDensityMult.log_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:19:12.15088+00:00
-- url     : https://prove2.me/theorems/0dd36793-7c36-5180-9119-ed76ac677b65
-- title:
--   Zero Density Mult: log le
-- statement:
--   The Zero Density Mult construction uses the log le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ReLtOneOfZero.lean#L22-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ReLtOneOfZero.lean#L22-L35

import Mathlib
import Definitions.hex_f5.hex_da.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FinsumMemLeOfSubset
import Definitions.hex_06.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NcardUnitCellsDirichletLZerosNearOneLeStatement
import Definitions.hex_d2.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ReLtOneOfZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Complex DirichletCharacter ArithmeticFunction MeasureTheory Filter Topology
open GlobalTheory GlobalTheory.ZeroDensityMult

theorem GlobalTheory.ZeroDensityMult.log_le {Q N t : ℝ} (hQ : 3 ≤ Q) (hN0 : 0 < N) (hN : N ≤ Q) (ht : |t| ≤ Q + 1) :
    Real.log (N * (|t| + 2)) ≤ 24 * Q ^ ((1 : ℝ) / 8) := by sorry
