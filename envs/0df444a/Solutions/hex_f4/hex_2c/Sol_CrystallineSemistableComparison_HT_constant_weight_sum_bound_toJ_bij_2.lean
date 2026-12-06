-- Prove2me | solution 2 for CrystallineSemistableComparison.HT.constant_weight_sum_bound.toJ_bij
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-05T17:46:57.598722+00:00
-- url     : https://prove2.me/submissions/4b9eaa09-348a-4af7-adae-bfc97fbd214a

import Mathlib
import Definitions.hex_d9.hex_18.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_IsFirstChernClassInFamily
import Definitions.hex_46.hex_ba.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LogarithmicDerivatives_CrystallineFirstChernExistsUnique
import Definitions.hex_8e.hex_06.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ChartGrConst
import Definitions.hex_22.hex_ce.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_Zar2
import Definitions.hex_9f.hex_4f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_IsFirstChernJBaseChange
import Theorems.hex_8f.hex_d1.Thm_P2M_CrystallineSemistableComparison_HT_constant_weight_sum_bound_toJ___f22f10d951b9
import Theorems.hex_45.hex_b3.Thm_GlobalTheory_CompanionTheory_CrystallineChernClass_mapH_bijective
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull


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
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris DividedPowers GroundTheory.PAdicHodge
open CrystallineSemistableComparison CrystallineSemistableComparison.HT CrystallineSemistableComparison.HT.constant_weight_sum_bound
open CH Pb GlobalTheory.CompanionTheory
variable {b : Base} {L : b.Fun} {Λ : Type} [CommRing Λ] (c : Λ →+* b.R)
namespace CrystallineSemistableComparison.HT.constant_weight_sum_bound
theorem _root_.solution (Q : ObjectProperty (Thick L)) (n : ℕ) : Function.Bijective ((toJ c Q).pull n) := by
  refine CrystallineChernClass.mapH_bijective _ (fun n => ⟨fun f g e => ?_, fun g => ?_⟩) n
  · funext s
    have := congrFun e s
    exact (toJ_τ c Q (s.obj (Fin.last n))).1 this
  · choose f hf using fun s : ComposableArrows Q.FullSubcategory n => (toJ_τ c Q (s.obj (Fin.last n))).2 (g s)
    exact ⟨f, funext hf⟩
end CrystallineSemistableComparison.HT.constant_weight_sum_bound
