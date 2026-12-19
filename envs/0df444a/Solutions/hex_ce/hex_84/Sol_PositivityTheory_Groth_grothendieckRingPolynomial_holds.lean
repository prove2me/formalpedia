-- Prove2me | solution 1 for PositivityTheory.Groth.grothendieckRingPolynomial_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-19T09:47:55.645674+00:00
-- url     : https://prove2.me/submissions/7ffbc8ff-0c0d-47b5-a1d8-b7b12b96b65c

import Mathlib
import Definitions.hex_4f.hex_81.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_GrothendieckRingPolynomial_GrothendieckRingPolynomialOfSeg
import Definitions.hex_45.hex_49.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SquareIntegrableSegments_HeadSeg
import Definitions.hex_8c.hex_5f.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_ComplementarySeries_SegmentJacquetSubquotients_SegmentRepresentation
import Definitions.hex_bd.hex_68.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_GrothendieckRingPolynomial_EssSquareIntegrableSegmentsHolds
import Theorems.hex_40.hex_b7.Thm_PositivityTheory_Groth_grothendieckRingPolynomial_of_seg
import Theorems.hex_b5.hex_7d.Thm_PositivityTheory_RgGu_segmentRepresentation


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.Groth
namespace PositivityTheory.Groth
theorem _root_.solution : GlobalTheory.Published.GrothendieckRingPolynomial :=
  grothendieckRingPolynomial_of_seg PositivityTheory.RgGu.segmentRepresentation
end PositivityTheory.Groth
