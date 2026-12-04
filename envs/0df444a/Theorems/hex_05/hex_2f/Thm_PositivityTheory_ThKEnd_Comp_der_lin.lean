-- Prove2me | Theorems.hex_05.hex_2f.Thm_PositivityTheory_ThKEnd_Comp_der_lin
-- name    : PositivityTheory.ThKEnd.Comp.der_lin
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T12:01:32.698094+00:00
-- url     : https://prove2.me/theorems/052f9714-f15f-5f16-9558-e659c0094134
-- title:
--   Comp: der lin
-- statement:
--   The Comp construction uses the der lin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/EigenKilling/FockActionFirstEq.lean#L63-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/EigenKilling/FockActionFirstEq.lean#L63-L76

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

theorem PositivityTheory.ThKEnd.Comp.der_lin (p : C → Bool) (v w : I → ℂ) (u : I × C → ℂ) : der p v w (lin u) =
    lin fun x => if p x.2 then v x.1 * ∑ b, w b * u (b, x.2) else -(w x.1 * ∑ a, v a * u (a, x.2)) := by sorry
