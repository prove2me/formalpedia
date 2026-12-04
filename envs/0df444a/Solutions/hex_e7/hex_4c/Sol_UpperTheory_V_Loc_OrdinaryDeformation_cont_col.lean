-- Prove2me | solution 1 for UpperTheory.V.Loc.OrdinaryDeformation.cont_col
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T01:03:54.177796+00:00
-- url     : https://prove2.me/submissions/5063d754-f008-4e83-a581-72efb8b98e87

import Definitions.hex_28.hex_0d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_IsInertiaInfiniteCyclotomic
import Definitions.hex_d3.hex_33.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_AdmSub
import Definitions.hex_c1.hex_b0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_AdmProd
import Definitions.hex_60.hex_04.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ConjugationByInvolution
import Definitions.hex_a5.hex_c9.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_AntidiagonalConjugation
import Definitions.hex_b9.hex_c0.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_SignActionTheta
import Definitions.hex_ae.hex_42.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_OrdinaryDeformation
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp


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
variable {l : ℕ} [Fact l.Prime] {X : Type} [TopologicalSpace X]
namespace UpperTheory.V.Loc.OrdinaryDeformation
theorem _root_.solution {G B : Type} [Group G] [TopologicalSpace G] [CommRing B] [TopologicalSpace B] [IsTopologicalRing B]
    (r : G →* GL (Fin 3) B) (h : ∀ a b, Continuous fun g => (r g : Matrix (Fin 3) (Fin 3) B) a b) :
    ContAction (colRep r) := by
  unfold ReciprocityTheory.Gal.ContAction
  refine continuous_pi fun a => ?_
  change Continuous fun p : G × (Fin 3 → B) => ∑ b, (r p.1 : Matrix (Fin 3) (Fin 3) B) a b * p.2 b
  exact continuous_finset_sum _ fun b _ => ((h a b).comp continuous_fst).mul ((continuous_apply b).comp continuous_snd)
end UpperTheory.V.Loc.OrdinaryDeformation
