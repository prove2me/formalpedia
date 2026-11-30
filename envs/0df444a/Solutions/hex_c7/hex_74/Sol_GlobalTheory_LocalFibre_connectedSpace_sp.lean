-- Prove2me | solution 1 for GlobalTheory.LocalFibre.connectedSpace_sp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T09:02:25.043448+00:00
-- url     : https://prove2.me/submissions/b20f8bf3-31ba-4df8-a02f-a188d72f4825

import Mathlib
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_20.hex_61.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_CubePullbacks_CubePull
import Definitions.hex_ef.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsPolAVPullbackOfIsLocalRing

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj MeasureTheory NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.LocalFibre
namespace GlobalTheory.LocalFibre
theorem _root_.solution (R : Type) [CommRing R] [IsLocalRing R] : ConnectedSpace (Sp R) := by
  have h : _root_.IsConnected (Set.univ : Set (PrimeSpectrum R)) := by
    refine ⟨⟨IsLocalRing.closedPoint R, trivial⟩, isPreconnected_of_forall (IsLocalRing.closedPoint R) fun x _ => ?_⟩
    exact ⟨closure {x}, Set.subset_univ _, (IsLocalRing.specializes_closedPoint x).mem_closure,
      subset_closure rfl, isPreconnected_singleton.closure⟩
  exact (connectedSpace_iff_univ.2 h : ConnectedSpace (PrimeSpectrum R))
end GlobalTheory.LocalFibre
