-- Prove2me | solution 1 for GlobalTheory.T.thetaSeriesRationalOnGoodCovers_of_untwisted
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T05:23:26.75817+00:00
-- url     : https://prove2.me/submissions/fedeef34-8b49-433b-ae92-c3a87fc92a31

import Mathlib
import Definitions.hex_ad.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ThetaSeriesRationalOnGoodCoversOfUntwisted
import Definitions.hex_16.hex_e1.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SeriesRatSOf
import Definitions.hex_17.hex_4f.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_TwistSeries
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_1a.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ThetaSeriesRationalOnGoodCoversOfUntwistedStatement
import Theorems.hex_aa.hex_cf.Thm_Formalism_L2_Th1_A_Q1_first
import Theorems.hex_da.hex_0c.Thm_GlobalTheory_SerStdTwist_seriesRatS_of_untwRatS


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
theorem _root_.solution : GlobalTheory.Published.RayClassFieldSt → GlobalTheory.SerStd.UntwRatS → GlobalTheory.SerStd.SeriesRatS := by
  first | exact @GlobalTheory.SerStdTwist.seriesRatS_of_untwRatS | exact GlobalTheory.SerStdTwist.seriesRatS_of_untwRatS | (intros; apply GlobalTheory.SerStdTwist.seriesRatS_of_untwRatS <;> assumption)
end _root_.GlobalTheory.T
