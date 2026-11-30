-- Prove2me | Theorems.hex_22.hex_0f.Thm_CompanionTheory_D_Inhab_TypeExists_fm_mul
-- name    : CompanionTheory.D.Inhab.TypeExists.fm_mul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T16:17:30.818798+00:00
-- url     : https://prove2.me/theorems/220f3976-1a91-5109-abad-e8a04f031714
-- title:
--   Type Exists: fm mul
-- statement:
--   The Type Exists construction uses the fm mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/NonemptyRepresentations/TypeExists.lean#L54-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/NonemptyRepresentations/TypeExists.lean#L54-L62

import Definitions.hex_ae.hex_63.Def_CompanionTheory_HarishChandraModules_NonemptyRepresentations_HWRepD
import Definitions.hex_85.hex_35.Def_CompanionTheory_HarishChandraModules_NonemptyRepresentations_TypeHW
import Definitions.hex_39.hex_dc.Def_CompanionTheory_HarishChandraModules_NonemptyRepresentations_ExpEntry
import Definitions.hex_f6.hex_5e.Def_CompanionTheory_HarishChandraModules_NonemptyRepresentations_TypeExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
open CompanionTheory CompanionTheory.D CompanionTheory.D.Inhab CompanionTheory.D.Inhab.TypeExists
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Qr Formalism.FourierDecayAlt.P CompanionTheory.D.Inhab
variable {k r : ℕ}
variable {z : Fin (2 * r + k + 1) → ℂ} {B : Fin k → Fin (2 * r + k + 1) → ℂ}

theorem CompanionTheory.D.Inhab.TypeExists.fm_mul (hz : inWb k r z) (hT : 0 < Tz k r z) (hB : IsFrameOf k r [z] B) (g : Mx k r) {h : Mx k r}
    (hh : h ∈ UWset k r z) : fm B (g * h) = fm B g * fm B h := by sorry
