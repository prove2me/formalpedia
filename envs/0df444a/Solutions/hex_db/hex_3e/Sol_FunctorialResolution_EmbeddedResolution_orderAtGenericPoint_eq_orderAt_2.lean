-- Prove2me | solution 2 for FunctorialResolution.EmbeddedResolution.orderAtGenericPoint_eq_orderAt
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:23:54.714918+00:00
-- url     : https://prove2.me/submissions/a55cece0-8b78-4c41-85c0-f8893f4937af

import Mathlib
import Definitions.hex_97.hex_1d.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_CoordinateDivisibility
import Definitions.hex_d2.hex_26.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_CoordinateDivisorSmoothness
import Definitions.hex_ac.hex_60.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_CoordinatePolynomialRing
import Definitions.hex_2f.hex_1c.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_ChartRing
import Definitions.hex_be.hex_94.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_EtaleChartExistence
import Definitions.hex_59.hex_01.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_StrictNormalCrossings
import Definitions.hex_49.hex_ba.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_IdealSheafOrder
import Definitions.hex_88.hex_6f.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_OrderAtGenericPoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
universe u
open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace
noncomputable section
open FunctorialResolution FunctorialResolution.EmbeddedResolution
theorem solution {X : Scheme.{u}} (I : X.IdealSheafData) {C : Set X}
    (hC : IsIrreducible C) :
    orderAtGenericPoint I hC = orderAt I hC.genericPoint := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
