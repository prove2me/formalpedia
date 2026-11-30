-- Prove2me | solution 1 for GlobalTheory.ZH.TwSec.isProd_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T12:42:22.954472+00:00
-- url     : https://prove2.me/submissions/c65c264f-3961-4df5-8287-2c761074fce0

import Mathlib
import Definitions.hex_23.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_PullChartIsLB
import Definitions.hex_d2.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsPartPartSec
import Definitions.hex_46.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DivCalc
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_59.hex_0e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_PrecompleteBases_PsbLb
import Definitions.hex_fc.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_PureWeightSectionToTwistedPolarisationPower
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_10.hex_32.Thm_GlobalTheory_ZH_TwSec_Cob_congr
import Theorems.hex_4f.hex_67.Thm_GlobalTheory_ZH_TwSec_cob_gen
import Theorems.hex_21.hex_f8.Thm_GlobalTheory_ZH_TwSec_cb_zero
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH
attribute [local instance] SplitExt.free SplitExt.finite MvPolynomial.gradedAlgebra
noncomputable section
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.TwSec
variable {S Z : Scheme.{0}} (E : SplitExt S)
variable {E}
variable (E)
namespace GlobalTheory.ZH.TwSec
theorem _root_.solution : IsProd E 0 :=
  ((cob_gen E.zeroTriv).refine Prod.fst fun _ => inf_le_left).congr fun y p q _ _ => by
    rw [cb_zero, inv_one, _root_.mul_one]
end GlobalTheory.ZH.TwSec
