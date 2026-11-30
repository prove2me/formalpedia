-- Prove2me | solution 1 for GlobalTheory.LBObs.Model.nonempty_of_isBas
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:07:15.790831+00:00
-- url     : https://prove2.me/submissions/0ce27929-b7de-4e7b-af3f-7c9543cdcf25

import Mathlib
import Definitions.hex_e5.hex_75.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsBasOpens
import Definitions.hex_4b.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsOb1NeZero
import Definitions.hex_55.hex_56.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsObUNeZero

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
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.LiftSys GlobalTheory.Obs GlobalTheory.Obs.Model
open GlobalTheory GlobalTheory.LBObs GlobalTheory.LBObs.Model
variable {X : Scheme.{0}} {C : Type} [Category.{0} C]
variable {R R₀ : Type} [CommRing R] [CommRing R₀] {I : Ideal R} {π : R →+* R₀} {R₁ : Type} [CommRing R₁] [Algebra R₀ R₁]
variable {s₀ : X ⟶ Sp R₀}
namespace GlobalTheory.LBObs.Model
theorem _root_.solution [Nonempty X] {V : C → X.Opens} (h : IsBas V) : Nonempty C :=
  ⟨(h.1 (Classical.arbitrary X) ⊤ trivial).choose⟩
end GlobalTheory.LBObs.Model
