-- Prove2me | solution 1 for GlobalTheory.CubePullLawChecks.rigPullIsGen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T16:57:59.132316+00:00
-- url     : https://prove2.me/submissions/0dc46909-6991-47d2-992b-87588f8184e2

import Mathlib
import Definitions.hex_7e.hex_82.Def_Development_AbelianVarietyTheory_Counterexamples_AbelianLawCounterexamples_GtBaseChangeSharp
import Definitions.hex_62.hex_3f.Def_Development_AbelianVarietyTheory_Counterexamples_ModuliSurvey_CubeMapTripleProductUnique
import Definitions.hex_86.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_AbelianSchemeLaw_GroupHomPullback
import Definitions.hex_ce.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_CubeConclusionIff
import Definitions.hex_2f.hex_b7.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_CubicalPullBaseChange
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_91.hex_81.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_glue_unit
import Theorems.hex_9c.hex_de.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_cocycle
import Theorems.hex_4c.hex_77.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_pull
import Theorems.hex_41.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_res
import Theorems.hex_a3.hex_86.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_self
import Theorems.hex_c1.hex_4c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_unit_ext
import Theorems.hex_9d.hex_55.Thm_ReciprocityTheory_ChartRestriction_G_Out_LBxP_isGen_pullAlong
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart
import Theorems.hex_3f.hex_8c.Thm_ReciprocityTheory_ChartRestriction_G_Pdiv_PullbackComparison_unit_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (gm gm_res gm_pull unit_ext exists_chart gm_cocycle gm_self glue_unit)
open GlobalTheory.GtCubeCompare (gw PM maps_iff_pm)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.CubePullLawChecks
namespace GlobalTheory.CubePullLawChecks
theorem _root_.solution : RigPullIsGenSt.{0} := by
  intro S S' G' G _ _ _ _ F e he L r _ hr
  exact Out.LBxP.isGen_pullAlong L F e (fun _ : PUnit => eSec G) (fun _ => 1)
    (fun _ => eSec G') (fun _ => he) r hr
end GlobalTheory.CubePullLawChecks
