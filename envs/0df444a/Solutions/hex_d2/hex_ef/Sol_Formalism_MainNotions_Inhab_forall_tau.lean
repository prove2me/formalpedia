-- Prove2me | solution 1 for Formalism.MainNotions.Inhab.forall_tau
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T08:28:17.408926+00:00
-- url     : https://prove2.me/submissions/efc25615-3ce7-4d5d-9cc2-b9c80785ed26

import Definitions.hex_09.hex_a2.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmLed
import Definitions.hex_71.hex_35.Def_Formalism_SharpRestriction_InertJacobiLevels_SecondTorsionCardPos

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Inhab
open Formalism.BasicNotions Formalism.FrobeniusOrbits NumberField
namespace Formalism.MainNotions.Inhab
theorem _root_.solution (D : D7) {Φ : ↥(D.R.Psi) → HCParam D.R → Prop} (h : ∀ g, Φ g ((coreOf D).2.2 g))
    (τ : D.what₂.Tau) : Φ (D.eTau τ) (D.hc τ) := by
  have h1 := h (D.eTau τ)
  have e : (coreOf D).2.2 (D.eTau τ) = D.hc τ := congrArg D.hc (D.eTau.symm_apply_apply τ)
  rwa [e] at h1
end Formalism.MainNotions.Inhab
