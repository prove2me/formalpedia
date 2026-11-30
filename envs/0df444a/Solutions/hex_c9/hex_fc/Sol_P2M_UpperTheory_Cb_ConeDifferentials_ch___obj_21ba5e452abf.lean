-- Prove2me | solution 1 for P2M_UpperTheory_Cb_ConeDifferentials_ch___obj_21ba5e452abf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T20:00:23.638448+00:00
-- url     : https://prove2.me/submissions/e3bd9b04-44ab-4aca-b98d-b9b3a41be22a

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
variable {J : Type} [Preorder J] (Z : J ⥤ PSh)
namespace UpperTheory.Cb.ConeDifferentials
theorem _root_.solution {n : ℕ} {T : Scheme.{0}ᵒᵖ} (x : Sx (hoc Z) (n+1) T) (i : Fin (n+2)) (k : Fin (n+1)) :
    (ch Z (((hoc Z).δ i).app T x)).obj k = (ch Z x).obj (i.succAbove k) := rfl
end UpperTheory.Cb.ConeDifferentials
