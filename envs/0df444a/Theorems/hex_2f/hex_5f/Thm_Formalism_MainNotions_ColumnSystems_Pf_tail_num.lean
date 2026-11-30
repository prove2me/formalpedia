-- Prove2me | Theorems.hex_2f.hex_5f.Thm_Formalism_MainNotions_ColumnSystems_Pf_tail_num
-- name    : Formalism.MainNotions.ColumnSystems.Pf.tail_num
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T20:54:42.053479+00:00
-- url     : https://prove2.me/theorems/2f5f9989-8825-5add-8fb7-e35631aa6e3e
-- title:
--   Pf: tail num
-- statement:
--   The Pf construction uses the tail num property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/ThresholdStandardLarge.lean#L138-L173
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/ThresholdStandardLarge.lean#L138-L173

import Definitions.hex_1f.hex_62.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CountLow
import Definitions.hex_4c.hex_04.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_ThresholdStandardLarge
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G Function

theorem Formalism.MainNotions.ColumnSystems.Pf.tail_num (a k C0 : ℝ) (N1 : ℕ) (ha : 9 ≤ a) (hk0 : 0 ≤ k) (hk : k ≤ a) (hN : 1 ≤ N1) (hC : 880 ≤ C0)
    (hL : 1 ≤ Real.log a) :
    (8 * a) ^ (4 * (N1 + 1) ^ 2) *
        (Real.exp (2 - C0 * (N1 : ℝ) ^ 2 * Real.log a / 5) * (8 * a + k) ^ ((2 * N1 + 2) ^ 2)) ≤
      Real.exp (-(C0 * (N1 : ℝ) ^ 2 * Real.log a) / 8) := by sorry
