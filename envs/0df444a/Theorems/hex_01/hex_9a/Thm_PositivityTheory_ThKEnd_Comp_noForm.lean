-- Prove2me | Theorems.hex_01.hex_9a.Thm_PositivityTheory_ThKEnd_Comp_noForm
-- name    : PositivityTheory.ThKEnd.Comp.noForm
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T12:01:50.38272+00:00
-- url     : https://prove2.me/theorems/019a8b0c-1212-51b9-a8a6-b1ef943b7a03
-- title:
--   Comp: no Form
-- statement:
--   The Comp construction uses the no Form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/EigenKilling/FockActionFirstEq.lean#L169-L201
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/EigenKilling/FockActionFirstEq.lean#L169-L201

import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_96.hex_9c.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_EigenKilling_FockActionFirstEq
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm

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
variable {P Q R S : ℕ}

theorem PositivityTheory.ThKEnd.Comp.noForm (m : ℤ) (hm : ((R + S : ℕ) : ℤ) < |m|) (hr : min R S < min P Q) (l : Pol P Q R S →ₗ[ℂ] ℂ)
    (h : ∀ Y : Mat P Q, IsKC Y → ∀ f, l (fockAct1 P Q R S Y f) = -((m : ℂ) / 2 * Y.trace) * l f) : l = 0 := by sorry
