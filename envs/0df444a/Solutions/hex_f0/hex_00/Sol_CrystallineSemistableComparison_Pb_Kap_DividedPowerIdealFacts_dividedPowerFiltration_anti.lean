-- Prove2me | solution 1 for CrystallineSemistableComparison.Pb.Kap.DividedPowerIdealFacts.dividedPowerFiltration_anti
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T06:36:14.834453+00:00
-- url     : https://prove2.me/submissions/e87dbc8f-830c-48ca-9bf7-8f9d7f499e1a

import Definitions.hex_58.hex_48.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_ChainOf
import Definitions.hex_df.hex_ca.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_SplittingFieldLattices_BcOnFalse
import Definitions.hex_5e.hex_1b.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_ValuationChainProofs_CgBasis
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
set_option maxHeartbeats 1000000
open CategoryTheory AlgebraicGeometry Limits GlobalTheory.LogCris DividedPowers
open CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Pb.Kap CrystallineSemistableComparison.Pb.Kap.DividedPowerIdealFacts
variable {A B : Type} [CommRing A] [CommRing B] {I : Ideal A} {J : Ideal B}
namespace CrystallineSemistableComparison.Pb.Kap.DividedPowerIdealFacts
theorem _root_.solution (γ : DividedPowers I) {r r' : ℕ} (h : r ≤ r') : pdP γ r' ≤ pdP γ r := by
  refine Ideal.span_le.2 ?_
  rintro _ ⟨L, hL, hr, rfl⟩
  exact Ideal.subset_span ⟨L, hL, h.trans hr, rfl⟩
end CrystallineSemistableComparison.Pb.Kap.DividedPowerIdealFacts
