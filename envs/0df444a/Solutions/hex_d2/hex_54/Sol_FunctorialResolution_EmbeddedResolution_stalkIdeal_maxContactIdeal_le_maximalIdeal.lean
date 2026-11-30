-- Prove2me | solution 1 for FunctorialResolution.EmbeddedResolution.stalkIdeal_maxContactIdeal_le_maximalIdeal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T22:25:27.463824+00:00
-- url     : https://prove2.me/submissions/060b0e4d-4745-48c9-bbec-0c3576febbf7

import Mathlib
import Definitions.hex_2f.hex_1c.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_ChartRing
import Definitions.hex_87.hex_45.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_EtaleCoordinates
import Definitions.hex_be.hex_94.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_EtaleChartExistence
import Definitions.hex_47.hex_94.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_FormallyEtaleCoordinates
import Definitions.hex_c4.hex_9e.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_JacobianCriterion
import Definitions.hex_14.hex_fc.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_LocalParameters
import Definitions.hex_59.hex_01.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_StrictNormalCrossings
import Definitions.hex_3b.hex_f8.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_SmoothCenterChart
import Definitions.hex_7b.hex_55.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_DerivativeIdealSheaf
import Definitions.hex_49.hex_ba.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_IdealSheafOrder
import Definitions.hex_03.hex_4a.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_DerivativeIdealSheafOrderDecrease
import Definitions.hex_05.hex_63.Def_Development_ResolutionOfSingularities_Foundations_Schemes_IdealSheafData
import Definitions.hex_bb.hex_8a.Def_Development_ResolutionOfSingularities_EmbeddedResolution_MaximalContactHypersurfaces_MaxContactIdeal
import Definitions.hex_d0.hex_78.Def_Development_ResolutionOfSingularities_Foundations_BlowupUniversalProperty
import Definitions.hex_88.hex_bf.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionOfSingularities
import Definitions.hex_a0.hex_e1.Def_Development_ResolutionOfSingularities_EmbeddedResolution_MaximalContactHypersurfaces_MaxContactCoordinate
import Theorems.hex_6f.hex_3b.Thm_FunctorialResolution_EmbeddedResolution_orderAt_maxContactIdeal_eq_one
import Theorems.hex_12.hex_60.Thm_FunctorialResolution_EmbeddedResolution_le_orderAt_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
universe u
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped TensorProduct
open FunctorialResolution FunctorialResolution.EmbeddedResolution
variable (k : Type u) [Field k] {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k))
variable [LocallyOfFiniteType p]
variable [CharZero k] [AlgebraicGeometry.Smooth p]
namespace FunctorialResolution.EmbeddedResolution
theorem _root_.solution (I : X.IdealSheafData) {m : ℕ}
    (hm : 1 ≤ m) {x : X} (hx : orderAt I x = (m : ℕ∞)) :
    stalkIdeal (maxContactIdeal k p I m) x ≤
      IsLocalRing.maximalIdeal ↑(X.presheaf.stalk x) := by
  have h1 : orderAt (maxContactIdeal k p I m) x = (1 : ℕ∞) :=
    orderAt_maxContactIdeal_eq_one k p I hm hx
  have h2 := (le_orderAt_iff (maxContactIdeal k p I m) x 1).mp (by rw [Nat.cast_one, h1])
  rw [pow_one] at h2
  exact h2
end FunctorialResolution.EmbeddedResolution
