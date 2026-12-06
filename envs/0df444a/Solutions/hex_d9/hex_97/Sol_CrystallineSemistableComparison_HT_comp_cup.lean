-- Prove2me | solution 1 for CrystallineSemistableComparison.HT.comp_cup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-05T18:43:56.315482+00:00
-- url     : https://prove2.me/submissions/e7bba0f7-121b-4f90-add5-5f83c6393eda

import Mathlib
import Definitions.hex_d9.hex_18.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_IsFirstChernClassInFamily
import Definitions.hex_55.hex_30.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_EtDefs
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_a9.hex_1a.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_IsLiftOneSOfLevEqOne
import Theorems.hex_ce.hex_61.Thm_CrystallineSemistableComparison_HT_pdOm_cup
import Theorems.hex_f0.hex_72.Thm_GlobalTheory_CompanionTheory_PerfFil_red_cris
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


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
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris DividedPowers GroundTheory.PAdicHodge Formalism.Per6
open CrystallineSemistableComparison CrystallineSemistableComparison.HT
open CH PAlg
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}
namespace CrystallineSemistableComparison.HT
theorem _root_.solution {M : Model l K} {r r' s i j : ℕ} (h : r + r' = s) {x : Fam M r i} {y : Fam M r' j} (hx : Comp x) (hy : Comp y) :
    Comp (cupS h x y) := fun n =>
  (pdOm_cup (CrystallineSemistableComparison.SH.redM (B.schFn M.p) (okToOC l K) false n) (RingHom.id _) (B.red_cris _ n.le_succ) h rfl
    (x (n + 1)) (y (n + 1))).trans
    (congrArg₂ ((pdPair (M.L false n) ((base l).cris n) h).cup rfl) (hx n) (hy n))
end CrystallineSemistableComparison.HT
