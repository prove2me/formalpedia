-- Prove2me | Theorems.hex_01.hex_4e.Thm_CrystallineSemistableComparison_Onto_CosieveSiteLaws_inU_pull
-- name    : CrystallineSemistableComparison.Onto.CosieveSiteLaws.inU_pull
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T10:45:17.892923+00:00
-- url     : https://prove2.me/theorems/014e9338-c68b-5346-a0af-f84163e3482b
-- title:
--   Cosieve Site Laws: in U pull
-- statement:
--   The Cosieve Site Laws construction uses the in U pull property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/HodgeSurjectivity/RelativeLiftCosieves/SiteLaws.lean#L54-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/HodgeSurjectivity/RelativeLiftCosieves/SiteLaws.lean#L54-L56

import Definitions.hex_9e.hex_97.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_CosieveBot
import Definitions.hex_2b.hex_88.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_RelativeLiftCosieves_SiteLaws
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
open CrystallineSemistableComparison.Onto.CosieveSiteLaws
variable {K : Type} [CommRing K] {W Z Y : Scheme.{0}}

theorem CrystallineSemistableComparison.Onto.CosieveSiteLaws.inU_pull (q : Z ⟶ Spec (CommRingCat.of K)) (u : Y ⟶ Z) (V : Z.Opens) (T : Thick (smFun Y (u ≫ q))) :
    inU (u ≫ q) (u ⁻¹ᵁ V) T ↔ inU q V ((smS u rfl).G.obj T) := by sorry
