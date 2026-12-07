-- Prove2me | Theorems.hex_16.hex_99.Thm_GlobalTheory_GoodTop_contDiffOn_dbar_apply
-- name    : GlobalTheory.GoodTop.contDiffOn_dbar_apply
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:38:18.954422+00:00
-- url     : https://prove2.me/theorems/16994be2-846a-5ff3-9a7d-b5ea3e204b67
-- title:
--   Good Top: cont Diff On dbar apply
-- statement:
--   The Good Top construction uses the cont Diff On dbar apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralDbarJacobianDetEqZeroOfCompactSupport.lean#L11-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralDbarJacobianDetEqZeroOfCompactSupport.lean#L11-L21

import Mathlib
import Definitions.hex_65.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EndValuedForm11Coeffs
import Definitions.hex_35.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetWirtingerAntiholomorphicDerivEqSumStatement
import Definitions.hex_84.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralAntiholomorphicDerivCompactSupportEqZeroStatement
import Definitions.hex_56.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralDbarJacobianDetEqZeroOfCompactSupport
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.CxPts GlobalTheory.ChartGlue GlobalTheory.FlagBundle GlobalTheory.HermFrame GlobalTheory.GoodMetric GlobalTheory.GoodTop
open ReciprocityTheory.L2DbarEstimates (V)
open scoped ContDiff Matrix
open GlobalTheory GlobalTheory.GoodTop

theorem GlobalTheory.GoodTop.contDiffOn_dbar_apply {n : ℕ} {U : Set (V n)} {f : V n → ℂ} (hU : IsOpen U)
    (hf : ContDiffOn ℝ 2 f U) (ξ : V n) : ContDiffOn ℝ 1 (fun x => dbar f x ξ) U := by sorry
