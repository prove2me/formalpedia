-- Prove2me | Theorems.hex_07.hex_74.Thm_GlobalTheory_TorsionIntegral_norm_sum_three_le
-- name    : GlobalTheory.TorsionIntegral.norm_sum_three_le
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T19:57:02.022553+00:00
-- url     : https://prove2.me/theorems/0774b230-a1f9-50d3-9a4d-57cbea30ca8e
-- title:
--   Torsion Integral: norm sum three le
-- statement:
--   The Torsion Integral construction uses the norm sum three le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/NormXLeOneOfNsmulEqZero.lean#L28-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/NormXLeOneOfNsmulEqZero.lean#L28-L29

import Mathlib
import Definitions.hex_89.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormAddOfLt
import Definitions.hex_6e.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormXLeOneOfNsmulEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.TorsionIntegral
open IsUltrametricDist WeierstrassCurve
variable {K : Type} [NormedField K] [IsUltrametricDist K]

theorem GlobalTheory.TorsionIntegral.norm_sum_three_le (a b c : K) : ‖a + b + c‖ ≤ max (max ‖a‖ ‖b‖) ‖c‖ := by sorry
