-- Prove2me | Theorems.hex_13.hex_bc.Thm_Formalism_MainNotions_flipTwoThree_nums_alg
-- name    : Formalism.MainNotions.flipTwoThree.nums_alg
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T21:24:12.474835+00:00
-- url     : https://prove2.me/theorems/13bca4fc-93e6-47f8-96b4-7e8c97e585fe
-- title:
--   flip Two Three: nums alg
-- statement:
--   The flip Two Three construction uses the nums alg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GlobalRankLatticeProofs/SevenLogLeLOfPowerBound.lean#L400-L439
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GlobalRankLatticeProofs/SevenLogLeLOfPowerBound.lean#L400-L439

import Definitions.hex_10.hex_e6.Def_Formalism_SharpRestriction_GlobalSchurBounds_FlipTwoThree
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_29.hex_b9.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_SevenLogLeLOfPowerBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipTwoThree
open Formalism.BasicNotions Formalism.MainNotions

theorem Formalism.MainNotions.flipTwoThree.nums_alg (N m l b' cL Cc Cn T G : ℝ) (hN : 1 ≤ N) (hm : 1 ≤ m) (hl1 : 1 ≤ l) (hlm : l ≤ m)
    (hK : cL + Cc + 6 * Cn + 9 ≤ m) (hcL : 3 ≤ cL) (hCc : 0 ≤ Cc) (hCn : 1 ≤ Cn) (hT : T ≤ Cc * m * l)
    (hG : G ≤ 2 * Cn * l) (hb : N * m ^ 4 ≤ b') :
    N ^ 2 * (cL * l + T) ≤ N * b' ∧ N * (cL * l) + T ≤ b' ∧
    m ^ 2 * N ^ 2 * (cL * l + T + G) ≤ N * b' * (cL * l) ∧ (1 + 2 * (2 * Cn + 4)) * m ^ 3 * N ≤ b' := by sorry
