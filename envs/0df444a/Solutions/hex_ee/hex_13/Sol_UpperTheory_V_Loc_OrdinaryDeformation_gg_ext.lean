-- Prove2me | solution 1 for UpperTheory.V.Loc.OrdinaryDeformation.gg_ext
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T01:07:33.571616+00:00
-- url     : https://prove2.me/submissions/d4af1c15-a52f-4628-96a3-94aabb89f37e

import Definitions.hex_28.hex_0d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_IsInertiaInfiniteCyclotomic
import Definitions.hex_d3.hex_33.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_AdmSub
import Definitions.hex_c1.hex_b0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_AdmProd
import Definitions.hex_60.hex_04.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ConjugationByInvolution
import Definitions.hex_a5.hex_c9.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_AntidiagonalConjugation
import Definitions.hex_b9.hex_c0.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_SignActionTheta
import Definitions.hex_ae.hex_42.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_OrdinaryDeformation

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc ReciprocityTheory.Gal Module UpperTheory.V.Loc UpperTheory.V.U3 UpperTheory.V.Alg IsLocalRing Topology
open UpperTheory UpperTheory.V UpperTheory.V.Loc UpperTheory.V.Loc.OrdinaryDeformation
variable {G R S T U : Type} [Group G] [CommRing R] [CommRing S] [CommRing T] [CommRing U] {m : ℕ}
namespace UpperTheory.V.Loc.OrdinaryDeformation
theorem _root_.solution (f₁ : R →+* S) (f₂ : R →+* T) (hf : ∀ x y, f₁ x = f₁ y → f₂ x = f₂ y → x = y) {x y : GG m R}
    (h₁ : GG.map f₁ x = GG.map f₁ y) (h₂ : GG.map f₂ x = GG.map f₂ y) : x = y :=
  SemidirectProduct.ext (Units.ext (Matrix.ext fun a b => hf _ _
    (congrFun (congrFun (congrArg GG.mat h₁) a) b) (congrFun (congrFun (congrArg GG.mat h₂) a) b)))
    (congrArg SemidirectProduct.right h₁ :)
end UpperTheory.V.Loc.OrdinaryDeformation
