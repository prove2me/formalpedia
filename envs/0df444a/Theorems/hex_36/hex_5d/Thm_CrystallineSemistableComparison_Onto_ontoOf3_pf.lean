-- Prove2me | Theorems.hex_36.hex_5d.Thm_CrystallineSemistableComparison_Onto_ontoOf3_pf
-- name    : CrystallineSemistableComparison.Onto.ontoOf3_pf
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-05T21:19:38.880482+00:00
-- url     : https://prove2.me/theorems/365d05a2-03c7-539c-823f-87006a6a31db
-- title:
--   Onto: onto Of3 pf
-- statement:
--   The Onto construction uses the onto Of3 pf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/HodgeSurjectivity/CupSurjectivity/OntoOf3Pf.lean#L18-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/HodgeSurjectivity/CupSurjectivity/OntoOf3Pf.lean#L18-L22

import Definitions.hex_ec.hex_68.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_CupSurjectivity_Tgt
import Definitions.hex_a7.hex_12.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_CupSurjectivity_MkDat
import Definitions.hex_0e.hex_48.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_CupSurjectivity_SurjOfCore
import Definitions.hex_73.hex_b4.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_CupSurjectivity_OntoOf3Pf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris
open CrystallineSemistableComparison CrystallineSemistableComparison.Onto
open Pb HT
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}

theorem CrystallineSemistableComparison.Onto.ontoOf3_pf : OntoOf3 := by sorry
