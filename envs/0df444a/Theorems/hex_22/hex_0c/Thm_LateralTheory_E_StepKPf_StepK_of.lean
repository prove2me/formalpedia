-- Prove2me | Theorems.hex_22.hex_0c.Thm_LateralTheory_E_StepKPf_StepK_of
-- name    : LateralTheory.E.StepKPf.StepK_of
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:58:10.819539+00:00
-- url     : https://prove2.me/theorems/220c18e4-272b-53d9-aca6-ee8607af8e23
-- title:
--   Step KPf: Step K of
-- statement:
--   The Step KPf construction uses the Step K of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/KummerInduction.lean#L54-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/KummerInduction.lean#L54-L70

import Definitions.hex_62.hex_dd.Def_Development_EtaleCohomology_EtaleSheaves_ContStepPf
import Definitions.hex_aa.hex_f0.Def_Development_EtaleCohomology_EtaleSheaves_KummerInduction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.E.t_E2Cut LateralTheory.E.ContPf LateralTheory.E.ContStepPf
open LateralTheory LateralTheory.E LateralTheory.E.StepKPf
variable {J : Type} [SmallCategory J]

theorem LateralTheory.E.StepKPf.StepK_of (hR : Restr) (hC : DiagramChase₂) : StepK := by sorry
