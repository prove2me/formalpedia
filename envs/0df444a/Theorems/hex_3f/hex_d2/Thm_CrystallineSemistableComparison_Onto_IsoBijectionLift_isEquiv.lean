-- Prove2me | Theorems.hex_3f.hex_d2.Thm_CrystallineSemistableComparison_Onto_IsoBijectionLift_isEquiv
-- name    : CrystallineSemistableComparison.Onto.IsoBijectionLift.isEquiv
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T11:02:01.400336+00:00
-- url     : https://prove2.me/theorems/3fd214a3-a912-5800-a3d2-5e9c52327528
-- title:
--   Iso Bijection Lift: is Equiv
-- statement:
--   The Iso Bijection Lift construction uses the is Equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/HodgeSurjectivity/RelativeLiftCosieves/IsoBij.lean#L187-L202
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/HodgeSurjectivity/RelativeLiftCosieves/IsoBij.lean#L187-L202

import Definitions.hex_d8.hex_5a.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_FirstChernCoboundary
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_b3.hex_40.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_RelativeLiftCosieves_AffRelOf
import Definitions.hex_2b.hex_88.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_RelativeLiftCosieves_SiteLaws
import Definitions.hex_18.hex_25.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_RelativeLiftCosieves_IsoBij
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
set_option linter.unusedVariables false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris DividedPowers
universe w w'
open CrystallineSemistableComparison CrystallineSemistableComparison.Onto
open Pb HT
open CrystallineSemistableComparison.Onto.IsoBijectionLift
variable {K : Type} [CommRing K] {Z Y : Scheme.{0}}
variable (π : Y ⟶ Z) (U : Z.Opens) [IsIso (π ∣_ U)]
variable (q : Z ⟶ Spec (CommRingCat.of K))
variable (V : Z.Opens) (hV : V ≤ U)
include hV

theorem CrystallineSemistableComparison.Onto.IsoBijectionLift.isEquiv (P : ObjectProperty (Thick (smFun Z q))) (P' : ObjectProperty (Thick (smFun Y (π ≫ q))))
    (hP : Cosieve P) (hPV : ∀ T, P T → inU q V T) (hP' : ∀ T, P' T → P ((smS π rfl).G.obj T))
    (hP'' : ∀ T, P ((smS π rfl).G.obj T) → P' T) :
    (P.lift (P'.ι ⋙ (smS π rfl).G) fun T => hP' _ T.property).IsEquivalence := by sorry
