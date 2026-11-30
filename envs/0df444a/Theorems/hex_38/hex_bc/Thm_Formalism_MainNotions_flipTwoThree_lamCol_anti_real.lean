-- Prove2me | Theorems.hex_38.hex_bc.Thm_Formalism_MainNotions_flipTwoThree_lamCol_anti_real
-- name    : Formalism.MainNotions.flipTwoThree.lamCol_anti_real
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T13:09:35.999101+00:00
-- url     : https://prove2.me/theorems/38bc688f-dce8-4451-8215-a6b9ca0a6bef
-- title:
--   flip Two Three: lam Col anti real
-- statement:
--   The flip Two Three construction uses the lam Col anti real property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GlobalRankLatticeProofs/SevenLogLeLOfPowerBound.lean#L140-L142
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GlobalRankLatticeProofs/SevenLogLeLOfPowerBound.lean#L140-L142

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

theorem Formalism.MainNotions.flipTwoThree.lamCol_anti_real (D : D7) (u : D.what₂.Word) (τ : D.what₂.Tau) (i j : ℕ) (hij : i ≤ j) (hj : j < D.R.k) :
    ((lamCol D u τ j : ℚ) : ℝ) ≤ ((lamCol D u τ i : ℚ) : ℝ) := by sorry
