-- Prove2me | solution 2 for PositivityTheory.Pf1.MbRank.ShiftVolumeBound.of_ais
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-17T23:24:00.668484+00:00
-- url     : https://prove2.me/submissions/01e61cf0-69ae-407e-a598-4cda24979194

import Mathlib
import Definitions.hex_b0.hex_11.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_DegreeOfIsIntersectionSystem
import Definitions.hex_9c.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_DegreeGenericOfDegree
import Definitions.hex_db.hex_9d.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_MoriwakiBigness_MoriwakiRankBounds_OfDegreeGeneric
import Definitions.hex_d5.hex_b6.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_MoriwakiBigness_MoriwakiRankBounds_OfUpper
import Definitions.hex_2a.hex_ce.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_MoriwakiBigness_MoriwakiRankBounds_OfAis
import Theorems.hex_60.hex_7e.Thm_PositivityTheory_Pf1_MbRank_ShiftSectionsRankUpper_of_ais
import Theorems.hex_75.hex_a5.Thm_PositivityTheory_Pf1_MbRank_ShiftVolumeBound_of_upper


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.Pf1 PositivityTheory.Pf1.MbRank
open GroundTheory.Heights₂.Heights.HilbertSamuel
namespace PositivityTheory.Pf1.MbRank
namespace ShiftVolumeBound
theorem _root_.solution (hSep : ShiftSectionSeparation.Statement) (hCount : SeparatedSmallCount.Statement)
    (hAIS : ReciprocityTheory.ChartRestriction.G.Geo.ArithIntersectionSystemStatement) : ShiftVolumeBound.Statement :=
  ShiftVolumeBound.of_upper hSep hCount (ShiftSectionsRankUpper.of_ais hAIS)
end ShiftVolumeBound
end PositivityTheory.Pf1.MbRank
