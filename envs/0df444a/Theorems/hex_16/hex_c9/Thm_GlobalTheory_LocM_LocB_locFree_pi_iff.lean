-- Prove2me | Theorems.hex_16.hex_c9.Thm_GlobalTheory_LocM_LocB_locFree_pi_iff
-- name    : GlobalTheory.LocM.LocB.locFree_pi_iff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T07:51:38.440135+00:00
-- url     : https://prove2.me/theorems/16c94311-b441-41a1-a184-3eaebb15116a
-- title:
--   Loc B: loc Free pi iff
-- statement:
--   The Loc B construction uses the loc Free pi iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ExtensionPropertyPi.lean#L780-L781
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ExtensionPropertyPi.lean#L780-L781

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

theorem GlobalTheory.LocM.LocB.locFree_pi_iff : (LocB.pi B α hα).LocFree ↔ ∀ v, (B v).LocFree := by sorry
