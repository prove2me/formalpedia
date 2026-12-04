-- Prove2me | Theorems.hex_01.hex_dc.Thm_PositivityTheory_ThKEnd_Comp_der_neg
-- name    : PositivityTheory.ThKEnd.Comp.der_neg
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T12:01:42.793706+00:00
-- url     : https://prove2.me/theorems/01dc9f80-af0a-50a7-a718-6f91652a4304
-- title:
--   Comp: der neg
-- statement:
--   The Comp construction uses the der neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/EigenKilling/FockActionFirstEq.lean#L57-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/EigenKilling/FockActionFirstEq.lean#L57-L61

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

theorem PositivityTheory.ThKEnd.Comp.der_neg (p : C → Bool) (v w : I → ℂ) (f) : der (fun c => !p c) v w f = -der p w v f := by sorry
