-- Prove2me | Theorems.hex_0d.hex_ed.Thm_FunctorialResolution_EmbeddedResolution_IsMaxContactHypersurface_comap_of_isSmoothDivisorStableUnderSmoothPullback
-- name    : FunctorialResolution.EmbeddedResolution.IsMaxContactHypersurface.comap_of_isSmoothDivisorStableUnderSmoothPullback
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-07T18:36:23.648988+00:00
-- url     : https://prove2.me/theorems/0ded47a5-9235-5f9e-b557-170b852c83a6
-- title:
--   Is Max Contact Hypersurface: comap of is Smooth Divisor Stable Under Smooth Pullback
-- statement:
--   The Is Max Contact Hypersurface construction uses the comap of is Smooth Divisor Stable Under Smooth Pullback property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/ResolutionOfSingularities/EmbeddedResolution/IdealPrincipalization/OrderReduction/SmoothDivisorSmoothPullback.lean#L111-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/ResolutionOfSingularities/EmbeddedResolution/IdealPrincipalization/OrderReduction/SmoothDivisorSmoothPullback.lean#L111-L125

import Mathlib
import Definitions.hex_3e.hex_22.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrictTransformCharts_CoordinateBlowupChart
import Definitions.hex_d2.hex_26.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_CoordinateDivisorSmoothness
import Definitions.hex_be.hex_94.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_EtaleChartExistence
import Definitions.hex_59.hex_01.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_StrictNormalCrossings
import Definitions.hex_6c.hex_35.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_SmoothDivisorEtaleChart
import Definitions.hex_88.hex_6f.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_OrderAtGenericPoint
import Definitions.hex_49.hex_ba.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_IdealSheafOrder
import Definitions.hex_30.hex_ad.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_OrderPullback
import Definitions.hex_f1.hex_a1.Def_Development_ResolutionOfSingularities_EmbeddedResolution_MaximalContactHypersurfaces_MaxContactHypersurface
import Definitions.hex_bb.hex_8a.Def_Development_ResolutionOfSingularities_EmbeddedResolution_MaximalContactHypersurfaces_MaxContactIdeal
import Definitions.hex_67.hex_b7.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReduction_MarkedBlowupSequenceBoundary
import Definitions.hex_c7.hex_46.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReduction_MaxContactReduction
import Definitions.hex_aa.hex_df.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReduction_BoundarySeparationBaseChange
import Definitions.hex_1a.hex_04.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReduction_SmoothDivisorSmoothPullback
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
noncomputable section
open FunctorialResolution FunctorialResolution.EmbeddedResolution

theorem FunctorialResolution.EmbeddedResolution.IsMaxContactHypersurface.comap_of_isSmoothDivisorStableUnderSmoothPullback {k : Type u} [Field k]
    [CharZero k] {P Y : Scheme.{u}} {p : P ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.LocallyOfFiniteType p] (g : Y ⟶ P)
    [AlgebraicGeometry.Smooth g] [AlgebraicGeometry.LocallyOfFiniteType (g ≫ p)]
    {A : P.IdealSheafData} {μ : ℕ} {H : P.IdealSheafData}
    (hdiv : IsSmoothDivisorStableUnderSmoothPullback.{u})
    (hH : IsSmoothDivisor p H)
    (h : IsMaxContactHypersurface k p A μ H) (hμ : 1 ≤ μ) :
    IsMaxContactHypersurface k (g ≫ p) (A.comap g) μ (H.comap g) := by sorry
