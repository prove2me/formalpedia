-- Prove2me | Theorems.hex_15.hex_20.Thm_UpperTheory_Top_eventually_rank_le_rpow_of_lt_one_div_fiftytwo
-- name    : UpperTheory.Top.eventually_rank_le_rpow_of_lt_one_div_fiftytwo
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T06:17:26.905305+00:00
-- url     : https://prove2.me/theorems/1520cd8a-a540-5826-a852-a1e569444d18
-- title:
--   Top: eventually rank le rpow of lt one div fiftytwo
-- statement:
--   The Top construction uses the eventually rank le rpow of lt one div fiftytwo property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CharacterBoxes/EventuallyRankLeRpowOfLtOneDivFiftytwo.lean#L5-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CharacterBoxes/EventuallyRankLeRpowOfLtOneDivFiftytwo.lean#L5-L126

import Definitions.hex_52.hex_12.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_PairRowIffQdRows
import Definitions.hex_d1.hex_01.Def_Development_AutomorphicArithmetic_CharacterBoxes_EventuallyRankLeRpowOfLtOneDivFiftytwo
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions GlobalTheory.EX

theorem UpperTheory.Top.eventually_rank_le_rpow_of_lt_one_div_fiftytwo :
    ∀ eps : ℝ, 0 < eps → eps < 1 / 52 → ∃ x0 : ℝ, ∀ (s : Scale) (R : Ranks), s.eps = eps → x0 ≤ s.x → RankVal s R →
      (R.t : ℝ) ≤ s.x ^ (400 : ℝ) := by sorry
