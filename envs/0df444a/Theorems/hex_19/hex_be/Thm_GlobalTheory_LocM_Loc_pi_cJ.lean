-- Prove2me | Theorems.hex_19.hex_be.Thm_GlobalTheory_LocM_Loc_pi_cJ
-- name    : GlobalTheory.LocM.Loc.pi_cJ
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T00:34:34.589701+00:00
-- url     : https://prove2.me/theorems/19bed7a1-33e7-5abf-aeeb-87271155c5ca
-- title:
--   Loc: pi c J
-- statement:
--   The Loc construction uses the pi c J property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ExtensionPropertyPi.lean#L420-L421
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ExtensionPropertyPi.lean#L420-L421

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
variable (L : ι → ModuliIntegralCharts.Loc D r j p)

theorem GlobalTheory.LocM.Loc.pi_cJ {Z : (Loc.pi L).Mdl} (v : ι) (y : (L v).Pt (Z v)) (n DF : ℕ) :
    (Loc.pi L).cJ (Z := Z) ⟨v, y⟩ n DF = (L v).cJ y n DF := by sorry

attribute [defeq] GlobalTheory.LocM.Loc.pi_cJ
