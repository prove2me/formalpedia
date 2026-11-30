-- Prove2me | solution 1 for P2M_UpperTheory_Cb_ConeDifferentials_cone___zero_ff2611873127
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T20:03:36.045038+00:00
-- url     : https://prove2.me/submissions/0d214a5d-1ea0-4753-a867-95bb4b0c6967

import Mathlib
import Definitions.hex_83.hex_c0.Def_Development_EtaleCohomology_CohomologicalPurity_LeafAugInjPf
import Definitions.hex_3a.hex_5c.Def_Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_HocolimAugmentationInjectiveOfPurityInputs
import Theorems.hex_96.hex_85.Thm_UpperTheory_Cb_ConeDifferentials_sx_ext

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
variable {J : Type} [Preorder J] (Z : J ⥤ PSh)
namespace UpperTheory.Cb.ConeDifferentials
theorem _root_.solution {n : ℕ} {T : Scheme.{0}ᵒᵖ} (x : Sx (hoc Z) n T) (e : (Z.flip.obj T).Elements)
    (φ : e ⟶ (ch Z x).obj 0) : ((hoc Z).δ 0).app T (cone Z x e φ) = x := by
  exact sx_ext Z _ _ fun k => rfl
end UpperTheory.Cb.ConeDifferentials
