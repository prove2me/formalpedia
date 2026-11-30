-- Prove2me | solution 1 for GlobalTheory.ConnDvr.injective_or_le_ker
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T10:40:35.13708+00:00
-- url     : https://prove2.me/submissions/3603d284-f65e-4f59-a43b-3b9742bfaf3c

import Mathlib
import Definitions.hex_cc.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsIsoAppTopOfIsPullbackOfSurjective
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_22.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ConnectedSpaceOfIsDomain

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.ConnDvr
namespace GlobalTheory.ConnDvr
theorem _root_.solution {V K : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    [Field K] (φ : V →+* K) :
    Function.Injective φ ∨ IsLocalRing.maximalIdeal V ≤ RingHom.ker φ := by
  by_cases h : RingHom.ker φ = ⊥
  · exact Or.inl ((RingHom.injective_iff_ker_eq_bot φ).2 h)
  · have hp : (RingHom.ker φ).IsPrime := RingHom.ker_isPrime φ
    have hm : (RingHom.ker φ).IsMaximal := Ring.DimensionLEOne.maximalOfPrime h hp
    exact Or.inr (IsLocalRing.eq_maximalIdeal hm).ge
end GlobalTheory.ConnDvr
