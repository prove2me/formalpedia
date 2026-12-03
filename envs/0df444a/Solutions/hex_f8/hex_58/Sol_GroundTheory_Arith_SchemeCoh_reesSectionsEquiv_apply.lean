-- Prove2me | solution 1 for GroundTheory.Arith.SchemeCoh.reesSectionsEquiv_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T18:36:54.229194+00:00
-- url     : https://prove2.me/submissions/0846ffdb-522e-4310-b9a0-c1678330b244

import Mathlib
import Definitions.hex_ea.hex_98.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_ReesSections
import Definitions.hex_a3.hex_a7.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_ReesSheaf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.SchemeCoh
open AlgebraicGeometry CategoryTheory Limits Opposite
universe u
noncomputable section
variable {A : Type u} [CommRing A] {I : Ideal A} {X : Scheme.{u}} [X.Over (Spec (.of A))]
  {F : X.Modules} {V : X.Opens}
variable (hF : IsCoherent F) (hV : IsAffineOpen V)
namespace GroundTheory.Arith.SchemeCoh
theorem _root_.solution (x : Γ(reesSheaf I F, reesPr I X ⁻¹ᵁ V)) :
    (reesSectionsEquiv I hF hV x : PolynomialModule A Γ(F, V)) = reesSectionsMap I hF hV x := rfl
end GroundTheory.Arith.SchemeCoh
