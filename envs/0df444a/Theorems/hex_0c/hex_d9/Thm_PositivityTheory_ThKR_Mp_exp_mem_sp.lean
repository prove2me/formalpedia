-- Prove2me | Theorems.hex_0c.hex_d9.Thm_PositivityTheory_ThKR_Mp_exp_mem_sp
-- name    : PositivityTheory.ThKR.Mp.exp_mem_sp
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-25T12:30:50.851673+00:00
-- url     : https://prove2.me/theorems/0cd9233d-a16f-4e18-94ac-476c38732ef3
-- title:
--   Mp: exp mem sp
-- statement:
--   The Mp construction uses the exp mem sp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/Reductions/MetaplecticDerivatives/MpFOne.lean#L54-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/Reductions/MetaplecticDerivatives/MpFOne.lean#L54-L69

import Definitions.hex_39.hex_8f.Def_Development_WeilBound_ThetaLifts_Reductions_MetaplecticDerivatives_ContinuousPair
import Definitions.hex_1f.hex_84.Def_Development_WeilBound_ThetaLifts_Reductions_MetaplecticDerivatives_MpFOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Complex SchwartzMap Matrix GlobalTheory.RealWeil PositivityTheory.ThKF.E Filter Topology PositivityTheory.ThKR.LL
open scoped Real ContDiff RealInnerProductSpace
open PositivityTheory PositivityTheory.ThKR PositivityTheory.ThKR.Mp
variable {l : Type} [Fintype l] [DecidableEq l]

theorem PositivityTheory.ThKR.Mp.exp_mem_sp {X : Mat l} (hX : X ∈ LieAlgebra.Symplectic.sp l ℝ) :
    NormedSpace.exp X ∈ Matrix.symplecticGroup l ℝ := by sorry
