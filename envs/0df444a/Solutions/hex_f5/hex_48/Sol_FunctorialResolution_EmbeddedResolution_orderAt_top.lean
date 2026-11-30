-- Prove2me | solution 1 for FunctorialResolution.EmbeddedResolution.orderAt_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-24T12:18:45.592541+00:00
-- url     : https://prove2.me/submissions/bb143838-f653-4e3e-9bd0-49a6967422ca

import Mathlib
import Definitions.hex_78.hex_14.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_IdealOrder
import Definitions.hex_2d.hex_ef.Def_Development_ResolutionOfSingularities_Foundations_Schemes_AffineOpens
import Definitions.hex_49.hex_ba.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_IdealSheafOrder
import Theorems.hex_88.hex_02.Thm_FunctorialResolution_EmbeddedResolution_stalkIdeal_top
import Theorems.hex_79.hex_00.Thm_FunctorialResolution_EmbeddedResolution_orderAt_eq_idealOrder
import Theorems.hex_90.hex_0b.Thm_FunctorialResolution_EmbeddedResolution_idealOrder_top


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open FunctorialResolution FunctorialResolution.EmbeddedResolution
open AlgebraicGeometry TopologicalSpace
universe u
variable {X : Scheme.{u}}
namespace FunctorialResolution.EmbeddedResolution
theorem _root_.solution (x : X) : orderAt (⊤ : X.IdealSheafData) x = 0 := by
  rw [orderAt_eq_idealOrder, stalkIdeal_top, idealOrder_top]
end FunctorialResolution.EmbeddedResolution
