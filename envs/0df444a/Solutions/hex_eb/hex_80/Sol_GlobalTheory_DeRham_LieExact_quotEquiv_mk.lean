-- Prove2me | solution 1 for GlobalTheory.DeRham.LieExact.quotEquiv_mk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T00:31:17.646282+00:00
-- url     : https://prove2.me/submissions/377c88d1-54bd-4f4a-9f9d-199864bc16d1

import Mathlib
import Definitions.hex_3b.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CrystallineConnectionFormCoboundaryZero
import Definitions.hex_bb.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_HomLieEquivScalarTmul
import Definitions.hex_f6.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_RosatiAdj
import Definitions.hex_1e.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsKSValueOneOfRetraction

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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
  CartesianMonoidalCategory MonObj TensorProduct DividedPowers
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding epsScale
open ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.GrpTangent GlobalTheory.CatCoh GlobalTheory.Cris
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.DeRham
variable {R R' R'' : Type} [CommRing R] [CommRing R'] [CommRing R''] {I : Ideal R} {I' : Ideal R'}
  {I'' : Ideal R''} {S S' S'' : Scheme.{0}}
variable (A B : Over (Sp R)) [GrpObj A] [GrpObj B]
variable {A B}
variable [IsCommMonObj A] [IsCommMonObj B] {O O' : Type} [CommRing O] [CommRing O']
namespace GlobalTheory.DeRham
namespace LieExact
theorem _root_.solution (H : LieExact A) (a : OAct O A) (h : HdR A) :
    H.quotEquiv a (Submodule.Quotient.mk h) = H.toLie a h := rfl
end LieExact
end GlobalTheory.DeRham
