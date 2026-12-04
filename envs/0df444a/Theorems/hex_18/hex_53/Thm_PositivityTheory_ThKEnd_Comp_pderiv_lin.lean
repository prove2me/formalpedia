-- Prove2me | Theorems.hex_18.hex_53.Thm_PositivityTheory_ThKEnd_Comp_pderiv_lin
-- name    : PositivityTheory.ThKEnd.Comp.pderiv_lin
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T12:02:02.015786+00:00
-- url     : https://prove2.me/theorems/185360dc-da09-5cd4-a20e-d37a6f4bd364
-- title:
--   Comp: pderiv lin
-- statement:
--   The Comp construction uses the pderiv lin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/EigenKilling/FockActionFirstEq.lean#L19-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/EigenKilling/FockActionFirstEq.lean#L19-L20

import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_96.hex_9c.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_EigenKilling_FockActionFirstEq
import Theorems.hex_ef.hex_56.Thm_Formalism_E_FockPermanent_pderiv_lin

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

theorem PositivityTheory.ThKEnd.Comp.pderiv_lin {σ : Type} [Fintype σ] (u : σ → ℂ) (j : σ) : pderiv j (lin u) = u j • (1 : MvPolynomial σ ℂ) := by sorry
