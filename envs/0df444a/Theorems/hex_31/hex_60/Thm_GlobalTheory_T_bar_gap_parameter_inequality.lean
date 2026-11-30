-- Prove2me | Theorems.hex_31.hex_60.Thm_GlobalTheory_T_bar_gap_parameter_inequality
-- name    : GlobalTheory.T.bar_gap_parameter_inequality
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T01:14:15.087345+00:00
-- url     : https://prove2.me/theorems/3160252e-9081-47d1-b38d-82ade99dce54
-- title:
--   T: bar gap parameter inequality
-- statement:
--   The T construction uses the bar gap parameter inequality property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BarGapParameterInequalityStatement.lean#L5-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BarGapParameterInequalityStatement.lean#L5-L9

import Mathlib
import Definitions.hex_c9.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BarGapParameterInequality
import Mathlib
import Definitions.hex_51.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BarGapParameterInequalityStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000

theorem GlobalTheory.T.bar_gap_parameter_inequality : ∀ (T D c0 h0 N f m k PP : ℝ), 4 * D + 4 ≤ T → 4 * T ^ 2 ≤ h0 → PP * T * N * f ^ 2 * m ^ 2 * k * D ≤ h0 →
    4 * (c0 + 2 * N + T + D + 1) ≤ h0 → 0 ≤ c0 → c0 ≤ 22 * f ^ 2 * N ^ 4 → D = f * (N * (N - 1) / 2) → 40 ≤ PP →
    N + 4 ≤ 2 * k → 2 ≤ m → 6 ≤ N → 8 ≤ f →
    (T + c0) * (T + D + 1) + c0 + 2 * N - 2 ≤ h0 ∧ 2 * N + D ≤ T := by sorry
