-- Prove2me | Theorems.hex_30.hex_aa.Thm_GlobalTheory_TsumCpowHol_norm_cpow_mul_log_le
-- name    : GlobalTheory.TsumCpowHol.norm_cpow_mul_log_le
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T11:49:35.640205+00:00
-- url     : https://prove2.me/theorems/30aa1607-c35d-51e7-b7ef-329aa7e81577
-- title:
--   Tsum Cpow Hol: norm cpow mul log le
-- statement:
--   The Tsum Cpow Hol construction uses the norm cpow mul log le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DirichletSeriesIntegralHolomorphic.lean#L26-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DirichletSeriesIntegralHolomorphic.lean#L26-L42

import Mathlib
import Definitions.hex_8d.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DirichletSeriesIntegralHolomorphic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology Metric
open GlobalTheory GlobalTheory.TsumCpowHol

theorem GlobalTheory.TsumCpowHol.norm_cpow_mul_log_le (c : ℝ) (hc : 0 < c) (s : ℂ) (δ lo hi : ℝ) (hδ : 0 < δ)
    (hlo : lo ≤ s.re - δ) (hhi : s.re + δ ≤ hi) :
    ‖(c : ℂ) ^ s * Complex.log c‖ ≤ 2 / δ * (c ^ lo + c ^ hi) := by sorry
