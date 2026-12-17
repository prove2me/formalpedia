-- Prove2me | solution 1 for GlobalTheory.ArithmeticHeightTower.Read1.isLB_twB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T17:10:41.237782+00:00
-- url     : https://prove2.me/submissions/a75f4332-7b9a-477f-9088-ccec51478ebe

import Mathlib
import Definitions.hex_3d.hex_55.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ArakelovCycleHeights_QpSndStr
import Definitions.hex_fc.hex_b8.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_ArakelovSingularities_Bridge
import Definitions.hex_4a.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_ArFormExistsOfInt
import Definitions.hex_9c.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_ArMixOfBaseInt
import Definitions.hex_47.hex_54.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_HeightProjectionOfInt
import Definitions.hex_36.hex_93.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ArakelovCycleHeights_ExistsMetricExtB
import Theorems.hex_39.hex_96.Thm_GlobalTheory_AbLaw_isLB_tw
import Theorems.hex_0d.hex_67.Thm_GlobalTheory_ProjSpace_O1_isLB
import Theorems.hex_a9.hex_70.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_pull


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
open CategoryTheory AlgebraicGeometry Limits TopologicalSpace Set MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.ProjSpace GlobalTheory.Points GlobalTheory.CxPts GlobalTheory.Cartier GlobalTheory.ArInt GlobalTheory.TwistTop
open GroundTheory.Arith.SchemeCoh GroundTheory.Arith.SchemeCoh.ProjSpace
open GlobalTheory GlobalTheory.ArithmeticHeightTower GlobalTheory.ArithmeticHeightTower.Read1
open GlobalTheory.Amb GlobalTheory.AmbMetric GlobalTheory.Published GlobalTheory.Published.Amb
namespace GlobalTheory.ArithmeticHeightTower.Read1
theorem _root_.solution (m : ℕ) (n : Fin (m + 1) → ℕ) (c : Fin m) (t : ℤ) : (twB m n c t).IsLB :=
  isLB_tw (LB.isLB_pull (O1_isLB ℤ _) _) (LB.isLB_pull (O1_isLB ℤ _) _) _
end GlobalTheory.ArithmeticHeightTower.Read1
