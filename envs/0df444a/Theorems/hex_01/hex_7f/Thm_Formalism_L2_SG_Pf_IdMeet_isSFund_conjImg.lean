-- Prove2me | Theorems.hex_01.hex_7f.Thm_Formalism_L2_SG_Pf_IdMeet_isSFund_conjImg
-- name    : Formalism.L2.SG.Pf.IdMeet.isSFund_conjImg
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T16:05:48.59487+00:00
-- url     : https://prove2.me/theorems/017f3b3b-ac4f-580e-a1b8-2633cb92df3e
-- title:
--   Id Meet: is SFund conj Img
-- statement:
--   The Id Meet construction uses the is SFund conj Img property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/IdMeetVolColPf.lean#L19-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/IdMeetVolColPf.lean#L19-L46

import Definitions.hex_f0.hex_4a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_IdMeetVolSteps
import Definitions.hex_70.hex_a1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_IdMeetVolColPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.IdMeet
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open scoped Classical ENNReal
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
open Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.L2.SG.PoincareInHH.Cut

theorem Formalism.L2.SG.Pf.IdMeet.isSFund_conjImg {D : D7} (X : HidaSetting D) (S S' : Set X.B.I.Ginf) (Ω : Set X.B.I.Ginf) (c : X.B.I.Ginf)
    (hS : ∀ s, s ∈ S' ↔ ∃ t ∈ S, c * t * c⁻¹ = s) (hΩ : IsSFund X.B.I S Ω) :
    IsSFund X.B.I S' ((fun s => c * s * c⁻¹) '' Ω) := by sorry
