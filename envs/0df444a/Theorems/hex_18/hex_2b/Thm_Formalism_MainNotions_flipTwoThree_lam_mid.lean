-- Prove2me | Theorems.hex_18.hex_2b.Thm_Formalism_MainNotions_flipTwoThree_lam_mid
-- name    : Formalism.MainNotions.flipTwoThree.lam_mid
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T21:05:45.220699+00:00
-- url     : https://prove2.me/theorems/182b37aa-347d-5cda-8e6d-890cfafeb03b
-- title:
--   flip Two Three: lam mid
-- statement:
--   The flip Two Three construction uses the lam mid property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GlobalRankLatticeProofs/SevenLogLeLOfPowerBound.lean#L215-L231
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GlobalRankLatticeProofs/SevenLogLeLOfPowerBound.lean#L215-L231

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

theorem Formalism.MainNotions.flipTwoThree.lam_mid {D : D7} (L : SizeData₂ D) (u : D.what₂.Word) (τ : D.what₂.Tau) (i : ℕ) (hi0 : 0 < i)
    (hik : i < D.R.k - 1) :
    0 ≤ ((lamCol D u τ i : ℚ) : ℝ) ∧ ((lamCol D u τ i : ℚ) : ℝ) ≤ L.Sc := by sorry
