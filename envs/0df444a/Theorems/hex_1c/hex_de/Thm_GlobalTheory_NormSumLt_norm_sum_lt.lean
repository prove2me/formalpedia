-- Prove2me | Theorems.hex_1c.hex_de.Thm_GlobalTheory_NormSumLt_norm_sum_lt
-- name    : GlobalTheory.NormSumLt.norm_sum_lt
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T13:00:54.505776+00:00
-- url     : https://prove2.me/theorems/1cde028e-116b-4690-a2ac-5756dee58bb5
-- title:
--   Norm Sum Lt: norm sum lt
-- statement:
--   The Norm Sum Lt construction uses the norm sum lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/NormSumLt.lean#L7-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/NormSumLt.lean#L7-L15

import Mathlib
import Definitions.hex_b7.hex_47.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NormSumLt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.NormSumLt
universe u_1

theorem GlobalTheory.NormSumLt.norm_sum_lt {K : Type u_1} [NormedField K] [IsUltrametricDist K] (s : Finset ℕ) (f : ℕ → K)
    {r : ℝ} (hr : (0 : ℝ) < r) (h : ∀ i ∈ s, ‖f i‖ < r) : ‖∑ i ∈ s, f i‖ < r := by sorry
