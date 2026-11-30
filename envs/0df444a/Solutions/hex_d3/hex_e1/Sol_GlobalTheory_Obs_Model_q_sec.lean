-- Prove2me | solution 1 for GlobalTheory.Obs.Model.q_sec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T02:41:09.361131+00:00
-- url     : https://prove2.me/submissions/f1c219c4-4f6b-4b70-8527-1af4e6affeaf

import Mathlib
import Definitions.hex_58.hex_e6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PrimitiveStructureSheafDegTwoVanish
import Definitions.hex_4b.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsOb1NeZero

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
open CategoryTheory AlgebraicGeometry KaehlerDifferential MonoidalCategory CartesianMonoidalCategory MonObj
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.LiftSys
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Obs GlobalTheory.Obs.Model
variable {R R₀ : Type} [CommRing R] [CommRing R₀] {I : Ideal R} {π : R →+* R₀} {R₁ : Type} [CommRing R₁] [Algebra R₀ R₁]
namespace GlobalTheory.Obs.Model
theorem _root_.solution (α : Aug I π R₁) (i : I) : α.q (sec α i) = 0 := (α.surj i.1 i.2).choose_spec.1
end GlobalTheory.Obs.Model
