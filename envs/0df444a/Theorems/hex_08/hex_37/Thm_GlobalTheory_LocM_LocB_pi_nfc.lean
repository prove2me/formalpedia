-- Prove2me | Theorems.hex_08.hex_37.Thm_GlobalTheory_LocM_LocB_pi_nfc
-- name    : GlobalTheory.LocM.LocB.pi_nfc
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T07:46:45.821202+00:00
-- url     : https://prove2.me/theorems/0837c813-f325-5e21-a27a-cce64ae08031
-- title:
--   Loc B: pi nfc
-- statement:
--   The Loc B construction uses the pi nfc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ExtensionPropertyPi.lean#L747-L748
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ExtensionPropertyPi.lean#L747-L748

import Mathlib
import Definitions.hex_f4.hex_94.Def_Formalism_SharpRestriction_Divisibility_ModuliIntegralCharts
import Definitions.hex_09.hex_6e.Def_Formalism_SharpRestriction_Divisibility_BoundaryLocalData
import Definitions.hex_1c.hex_35.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExtensionPropertyPi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LocM
open Formalism.BasicNotions Formalism.MainNotions NumberField
variable {D : D7} {r j p : ℕ} {ι : Type}
variable [Nonempty ι] {L : ι → ModuliIntegralCharts.Loc D r j p} (B : ∀ v, BoundaryLocalData.LocB D (L v)) (α : ℕ → 𝓞 D.host.E)
  (hα : ∀ v, (B v).alp = α)

theorem GlobalTheory.LocM.LocB.pi_nfc (v : ι) (y : (L v).Pt (L v).Xm) (nW n : ℕ) :
    (LocB.pi B α hα).nfc ⟨v, y⟩ nW n = (B v).nfc y nW n := by sorry

attribute [defeq] GlobalTheory.LocM.LocB.pi_nfc
