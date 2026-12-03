-- Prove2me | solution 1 for GlobalTheory.T.top_mixed_limit_of_resolution
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T18:42:45.401364+00:00
-- url     : https://prove2.me/submissions/8642977c-39c5-4a75-871a-9e551c9b8cad

import Mathlib
import Definitions.hex_ae.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_TopMixedLimitOfResolution
import Mathlib
import Definitions.hex_66.hex_47.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PStokesLimitTTop
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
import Definitions.hex_12.hex_28.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_TopMixedLimitOfResolutionStatement
import Theorems.hex_e9.hex_62.Thm_GlobalTheory_CompanionTheory_Ar_Giv_mixed_limit


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ReciprocityTheory.ChartRestriction.G.Geo.ResK.ResKStatement → GroundTheory.Heights₂.Heights.LowerBoundFree.TopNMixedLimit.Statement := by
  first | exact @GlobalTheory.CompanionTheory.Ar.Giv.mixed_limit | exact GlobalTheory.CompanionTheory.Ar.Giv.mixed_limit | (intros; apply GlobalTheory.CompanionTheory.Ar.Giv.mixed_limit <;> assumption)
end _root_.GlobalTheory.T
