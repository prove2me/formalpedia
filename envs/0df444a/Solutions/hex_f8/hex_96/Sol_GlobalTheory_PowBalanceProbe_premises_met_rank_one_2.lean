-- Prove2me | solution 2 for GlobalTheory.PowBalanceProbe.premises_met_rank_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T17:00:54.685595+00:00
-- url     : https://prove2.me/submissions/62709337-606c-4138-8642-ff77a7d42bde

import Mathlib
import Definitions.hex_70.hex_a0.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_DiagonalPowerBalanced
import Definitions.hex_b5.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BoxTauBalOfLinear
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_90.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_LocGenOfTrivial
import Definitions.hex_4e.hex_33.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LocZeroTranslDiffComp
import Definitions.hex_a9.hex_48.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TauBalOfSubsingleton
import Definitions.hex_d5.hex_07.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_RosatiAdjOfPoints
import Definitions.hex_1a.hex_2b.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_ExistsPowWithAction
import Definitions.hex_5c.hex_27.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_InhTate
import Definitions.hex_2a.hex_e5.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_PremisesMetRankOne
import Theorems.hex_88.hex_7b.Thm_GlobalTheory_PowBalanceProbe_premises_met
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_e2.hex_6d.Thm_GlobalTheory_PowActProbe_premises_met


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CechPic GlobalTheory.TripleProd GlobalTheory.IndefiniteRowSideFullHecke.DiagonalPowerBalanced
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.PowBalanceProbe
variable {R : Type} [CommRing R] [IsDomain R]
namespace GlobalTheory.PowBalanceProbe
theorem _root_.solution (n : ℕ) :
    ∃ (D' : DegData InhTate.R InhTate.I) (p : IsPowDeg D'.toPre InhTate.tateData.toPre n),
      DiagOnB p (𝟙 _) (𝟙 _) ∧ DiagOnX p id id ∧ CLinear InhTate.tateData.toPre (𝟙 _) id ∧
        InhTate.tateData.toPre.TauBal (𝟙 _) (𝟙 _) id id :=
  premises_met _ _ n
end GlobalTheory.PowBalanceProbe
