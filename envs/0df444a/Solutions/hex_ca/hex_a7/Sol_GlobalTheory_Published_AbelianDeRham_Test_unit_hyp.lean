-- Prove2me | solution 1 for GlobalTheory.Published.AbelianDeRham.Test.unit_hyp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:21:25.043473+00:00
-- url     : https://prove2.me/submissions/0e4e40db-62d1-4041-8824-0a45830872d4

import Mathlib
import Definitions.hex_6c.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrysToDRBijective_ca93d872d6a16924
import Definitions.hex_d6.hex_71.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_ExistsUniqueEqConstMulEllTheta
import Definitions.hex_9d.hex_0d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_LinCombTrivG
import Definitions.hex_9c.hex_95.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CommAlgFunctorCohomologyTwoEqZeroOfIsInitial_3b80a6c8b94db137

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.DeRham
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Published GlobalTheory.Published.AbelianDeRham GlobalTheory.Published.AbelianDeRham.Test
variable (R : Type) [CommRing R]
namespace GlobalTheory.Published.AbelianDeRham.Test
theorem _root_.solution : IsAbelianScheme (𝟙_ (Over (Sp R))) ∧
    SmoothOfRelativeDimension 0 (𝟙_ (Over (Sp R))).hom :=
  ⟨(ReciprocityTheory.ChartRestriction.G.Out.Inh.zeroPolAV (Sp R)).isAb,
    (ReciprocityTheory.ChartRestriction.G.Out.Inh.zeroPolAV (Sp R)).smoothDim⟩
end GlobalTheory.Published.AbelianDeRham.Test
