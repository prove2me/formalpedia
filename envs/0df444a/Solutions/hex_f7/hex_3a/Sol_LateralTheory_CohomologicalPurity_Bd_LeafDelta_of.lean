-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.Bd.LeafDelta_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T19:59:19.674328+00:00
-- url     : https://prove2.me/submissions/480714c2-3452-4d1e-9a48-dcbfb78ad018

import Definitions.hex_bf.hex_bf.Def_Development_EtaleCohomology_CohomologicalPurity_LeafBdCut
import Definitions.hex_f4.hex_e1.Def_Development_EtaleCohomology_CohomologicalPurity_LeafDeltaPf
import Theorems.hex_2c.hex_52.Thm_LateralTheory_CohomologicalPurity_Bd_Tri_add
import Theorems.hex_04.hex_55.Thm_LateralTheory_CohomologicalPurity_Bd_Good_mk_zero
import Theorems.hex_24.hex_78.Thm_LateralTheory_CohomologicalPurity_Bd_Good_mk_eq
import Theorems.hex_b1.hex_21.Thm_LateralTheory_CohomologicalPurity_Bd_tri_zero
import Theorems.hex_9e.hex_f0.Thm_LateralTheory_CohomologicalPurity_Bd_Tri_ker
import Theorems.hex_c8.hex_98.Thm_LateralTheory_CohomologicalPurity_Bd_Good_tri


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
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Bd
variable {R : Type} [CommRing R] {A B D : Cx R} {i : A ⟶ B} {l r : B ⟶ D} {I : Cx R}
namespace LateralTheory.CohomologicalPurity.Bd
theorem _root_.solution : LeafDelta := by
  intro R _ A B D i l r I hG n
  choose c b hcb using fun a : Cocycle A I n => hG.tri a
  let F : Cocycle A I n →+ (hpb r I (n + 1)).ker :=
    AddMonoidHom.mk' (fun a => ⟨CohomologyClass.mk (b a), (hcb a).ker⟩) (fun a a' => by
      apply Subtype.ext
      change CohomologyClass.mk (b (a + a')) = CohomologyClass.mk (b a) + CohomologyClass.mk (b a')
      rw [← CohomologyClass.mk_add]
      exact hG.mk_eq (hcb _) ((hcb a).add (hcb a')) (by rw [sub_self]; exact zero_mem _))
  refine ⟨CohomologyClass.descAddMonoidHom F ?_, ?_⟩
  · intro a ha
    rw [AddMonoidHom.mem_ker]
    apply Subtype.ext
    change CohomologyClass.mk (b a) = 0
    rw [← CohomologyClass.mk_zero D I (n + 1)]
    exact hG.mk_eq (hcb a) tri_zero (by rw [sub_zero]; exact ha)
  · intro a c' b' h
    change CohomologyClass.mk (b a) = _
    exact hG.mk_eq (hcb a) h (by rw [sub_self]; exact zero_mem _)
end LateralTheory.CohomologicalPurity.Bd
