-- Prove2me | Theorems.hex_0e.hex_79.Thm_GlobalTheory_LocM_LocB_vthF_pi_iff
-- name    : GlobalTheory.LocM.LocB.vthF_pi_iff
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T07:47:02.272987+00:00
-- url     : https://prove2.me/theorems/0e7947d8-4e44-5e08-b86a-e9ca089adde2
-- title:
--   Loc B: vth F pi iff
-- statement:
--   The Loc B construction uses the vth F pi iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ExtensionPropertyPi.lean#L795-L802
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ExtensionPropertyPi.lean#L795-L802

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

theorem GlobalTheory.LocM.LocB.vthF_pi_iff : (LocB.pi B α hα).VthF ↔ ∀ v, (B v).VthF := by sorry
