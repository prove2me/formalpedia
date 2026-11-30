-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.Bd.ExactPf.pb_w
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T19:37:24.287544+00:00
-- url     : https://prove2.me/submissions/710560a2-40c0-4648-b440-ca2fa72d97dc

import Definitions.hex_bf.hex_bf.Def_Development_EtaleCohomology_CohomologicalPurity_LeafBdCut
import Definitions.hex_a0.hex_f9.Def_Development_EtaleCohomology_CohomologicalPurity_LeafExactPf
import Theorems.hex_36.hex_c7.Thm_LateralTheory_CohomologicalPurity_Bd_pb_pb


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex.HomComplex
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Bd LateralTheory.CohomologicalPurity.Bd.ExactPf
variable {R : Type} [CommRing R] {A B D I : Cx R}
namespace LateralTheory.CohomologicalPurity.Bd.ExactPf
theorem _root_.solution {i : A ⟶ B} {l r : B ⟶ D} (w : i ≫ l = i ≫ r) {n : ℤ} (c : Cochain D I n) :
    pb i (pb l c) = pb i (pb r c) := by
  rw [pb_pb, pb_pb, w]
end LateralTheory.CohomologicalPurity.Bd.ExactPf
