-- Prove2me | solution 1 for UpperTheory.Cb.ConeDifferentials.res_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T20:00:09.81125+00:00
-- url     : https://prove2.me/submissions/0ba2572e-3796-4008-90bf-43575f9d50b1

import Mathlib
import Definitions.hex_83.hex_c0.Def_Development_EtaleCohomology_CohomologicalPurity_LeafAugInjPf
import Definitions.hex_3a.hex_5c.Def_Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_HocolimAugmentationInjectiveOfPurityInputs

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.CohomologicalPurity.TubeCut
open UpperTheory UpperTheory.Cb UpperTheory.Cb.ConeDifferentials
variable {R : Type} [CommRing R]
namespace UpperTheory.Cb.ConeDifferentials
theorem _root_.solution (E : Spc) (n : ℕ) {T T' : Scheme.{0}ᵒᵖ} (f : T ⟶ T') (s : Sx E n T) :
    ((((chainsP R).obj E).X n).map f).hom (gen E n T s) = gen E n T' (((E.obj (op (SimplexCategory.mk n))).map f) s) :=
  Finsupp.mapDomain_single
end UpperTheory.Cb.ConeDifferentials
