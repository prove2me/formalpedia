-- Prove2me | Theorems.hex_25.hex_27.Thm_P2M_GlobalTheory_scale_log_mul_b__le_b_86e7848bf480
-- name    : P2M_GlobalTheory_scale_log_mul_b__le_b_86e7848bf480
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T23:32:43.333487+00:00
-- url     : https://prove2.me/theorems/2527cdb5-54eb-5583-a9bb-bbd571a6d30f
-- title:
--   P2 M Global Theory scale log mul b  le b 86e7848bf480: P2 M Global Theory scale log mul b  le b 86e7848bf480
-- statement:
--   The P2 M Global Theory scale log mul b  le b 86e7848bf480 construction uses the P2 M Global Theory scale log mul b  le b 86e7848bf480 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ScaleLogMulLeSizeRatio.lean#L9-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ScaleLogMulLeSizeRatio.lean#L9-L60

import Mathlib
import Definitions.hex_a8.hex_32.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_Alternates
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_dc.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ScaleLogMulLeSizeRatio
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.HTW Formalism.BasicNotions Formalism.FrobeniusOrbits
open GlobalTheory

theorem P2M_GlobalTheory_scale_log_mul_b__le_b_86e7848bf480 : ∀ eps C A : ℝ, 0 < eps → 0 ≤ C → 0 ≤ A → ∃ x0 : ℝ, ∀ s : Scale,
    s.eps = eps → x0 ≤ s.x → C * (A * Real.log s.x + 1) * s.b' ≤ s.b := by sorry

alias «GlobalTheory».«scale_log_mul_b'_le_b» := P2M_GlobalTheory_scale_log_mul_b__le_b_86e7848bf480
