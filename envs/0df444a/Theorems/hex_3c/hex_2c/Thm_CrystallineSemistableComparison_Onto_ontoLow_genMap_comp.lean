-- Prove2me | Theorems.hex_3c.hex_2c.Thm_CrystallineSemistableComparison_Onto_ontoLow_genMap_comp
-- name    : CrystallineSemistableComparison.Onto.ontoLow_genMap_comp
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T21:01:12.849012+00:00
-- url     : https://prove2.me/theorems/3c2caadb-542b-5c89-a44f-4b3712bcfdb9
-- title:
--   Onto: onto Low gen Map comp
-- statement:
--   The Onto construction uses the onto Low gen Map comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/HodgeSurjectivity/CupSurjectivity/OntoLow.lean#L23-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/HodgeSurjectivity/CupSurjectivity/OntoLow.lean#L23-L28

import Definitions.hex_a4.hex_84.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_HodgeTateFromSandwich
import Definitions.hex_e4.hex_37.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_CupSurjectivity_OntoLow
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

theorem CrystallineSemistableComparison.Onto.ontoLow_genMap_comp (M N : Model l K) (p : N.X ⟶ M.X) (s : M.X ⟶ N.X) (hp : p ≫ M.p = N.p)
    (hs : s ≫ N.p = M.p) (hsp : s ≫ p = 𝟙 _) : Model.genMap s hs ≫ Model.genMap p hp = 𝟙 M.gen := by sorry
