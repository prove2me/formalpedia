-- Prove2me | solution 1 for PositivityTheory.jumpWindows.almost_everywhere_spherical_of_G1
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T07:03:42.435455+00:00
-- url     : https://prove2.me/submissions/f5e3c6a6-a2bf-432e-9f3f-d937d6c147f7

import Definitions.hex_67.hex_f9.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_WhittakerVanishingImpliesZero
import Definitions.hex_4c.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SphericalAlmostEverywhereOfBounded
import Definitions.hex_31.hex_59.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_AlmostEverywhereSphericalOfG1
import Theorems.hex_56.hex_09.Thm_GlobalTheory_CompanionTheory_StrongMultOne_spherical_almost_everywhere_of_bounded
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.jumpWindows
theorem solution : G1 → AlmostEverywhereSpherical := by
  exact GlobalTheory.CompanionTheory.StrongMultOne.spherical_almost_everywhere_of_bounded
