-- Prove2me | Theorems.hex_26.hex_15.Thm_PositivityTheory_ThKEnd_Comp_lin_apply
-- name    : PositivityTheory.ThKEnd.Comp.lin_apply
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T21:20:25.961507+00:00
-- url     : https://prove2.me/theorems/26154c4e-531b-5206-beaf-fb718e38d329
-- title:
--   Comp: lin apply
-- statement:
--   The Comp construction uses the lin apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/EigenKilling/FockActionFirstEq.lean#L16-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/EigenKilling/FockActionFirstEq.lean#L16-L17

import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_96.hex_9c.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_EigenKilling_FockActionFirstEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKEnd PositivityTheory.ThKEnd.Comp
open MvPolynomial Formalism.BasicNotions.TH
open scoped Classical Matrix
variable {I C : Type} [Fintype I] [Fintype C]

theorem PositivityTheory.ThKEnd.Comp.lin_apply {σ : Type} [Fintype σ] (u : σ → ℂ) : lin u = ∑ i, u i • (X i : MvPolynomial σ ℂ) := by sorry
