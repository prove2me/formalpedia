-- Prove2me | solution 1 for FunctorialResolution.EmbeddedResolution.smooth_isReduced
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-25T17:30:11.304082+00:00
-- url     : https://prove2.me/submissions/18adbb00-b399-4515-844b-12e3e0f883a6

import Mathlib
import Definitions.hex_be.hex_94.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_EtaleChartExistence
import Definitions.hex_59.hex_01.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_StrictNormalCrossings
import Definitions.hex_2d.hex_ef.Def_Development_ResolutionOfSingularities_Foundations_Schemes_AffineOpens
import Definitions.hex_b3.hex_34.Def_Development_ResolutionOfSingularities_EmbeddedResolution_AlgebraicPreliminaries_RegularLocalRing
import Definitions.hex_6d.hex_01.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_SmoothRegular
import Theorems.hex_d3.hex_e5.Thm_FunctorialResolution_EmbeddedResolution_isReduced_of_smooth

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
universe u
open CategoryTheory AlgebraicGeometry
open FunctorialResolution FunctorialResolution.EmbeddedResolution
namespace FunctorialResolution.EmbeddedResolution
theorem _root_.solution {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (hp : AlgebraicGeometry.Smooth p) :
    IsReduced X := by
  have := hp
  exact isReduced_of_smooth p
end FunctorialResolution.EmbeddedResolution
