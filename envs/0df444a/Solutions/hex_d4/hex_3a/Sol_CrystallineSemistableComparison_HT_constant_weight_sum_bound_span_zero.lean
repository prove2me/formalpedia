-- Prove2me | solution 1 for CrystallineSemistableComparison.HT.constant_weight_sum_bound.span_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T20:40:35.859487+00:00
-- url     : https://prove2.me/submissions/fbfe722e-8144-46c7-8d38-af3f7b1734a1

import Mathlib
import Definitions.hex_d9.hex_18.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_IsFirstChernClassInFamily
import Definitions.hex_46.hex_ba.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LogarithmicDerivatives_CrystallineFirstChernExistsUnique
import Definitions.hex_8e.hex_06.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ChartGrConst
import Definitions.hex_22.hex_ce.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_Zar2
import Definitions.hex_9f.hex_4f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_IsFirstChernJBaseChange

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
theorem _root_.solution (Q : ObjectProperty (Thick L)) (T : Q.FullSubcategory) : (IdF.span (sP Q).A (0 : b.R)).S T = ⊥ := by
  change Ideal.span {algebraMap b.R ((sP Q).A.obj T) 0} = ⊥
  rw [map_zero, Ideal.span_singleton_eq_bot]
end CrystallineSemistableComparison.HT.constant_weight_sum_bound
