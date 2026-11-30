-- Prove2me | solution 1 for P2M_UpperTheory_Cb_ConeDifferentials_cone___succ_5c7b7fcc5306
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T20:03:36.106875+00:00
-- url     : https://prove2.me/submissions/9ac0d4d6-9b5d-48a7-981f-d405ee034ae4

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
theorem _root_.solution {n : ℕ} {T : Scheme.{0}ᵒᵖ} (x : Sx (hoc Z) (n+1) T) (e : (Z.flip.obj T).Elements)
    (φ : e ⟶ (ch Z x).obj 0) (i : Fin (n+2)) (φ' : e ⟶ (ch Z (((hoc Z).δ i).app T x)).obj 0) :
    ((hoc Z).δ i.succ).app T (cone Z x e φ) = cone Z (((hoc Z).δ i).app T x) e φ' := by
  apply sx_ext
  intro k
  refine Fin.cases ?_ (fun j => ?_) k
  · rfl
  · change (ch Z (cone Z x e φ)).obj (i.succ.succAbove j.succ) = (ch Z x).obj (i.succAbove j)
    rw [Fin.succ_succAbove_succ]
    rfl
end UpperTheory.Cb.ConeDifferentials
