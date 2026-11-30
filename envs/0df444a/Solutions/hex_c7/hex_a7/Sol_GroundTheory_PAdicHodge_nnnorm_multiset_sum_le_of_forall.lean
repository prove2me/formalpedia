-- Prove2me | solution 1 for GroundTheory.PAdicHodge.nnnorm_multiset_sum_le_of_forall
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T13:45:22.060291+00:00
-- url     : https://prove2.me/submissions/7f5de948-48e1-4b5e-a166-17de8bce9970

import Mathlib
import Definitions.hex_d7.hex_e6.Def_GroundTheory_PAdicHodge_ExtRobbaRootPoly

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open Polynomial
variable {F : Type*} [NontriviallyNormedField F] [IsUltrametricDist F]
namespace GroundTheory.PAdicHodge
theorem _root_.solution {m : Multiset F} {B : NNReal} (h : ∀ x ∈ m, ‖x‖₊ ≤ B) :
    ‖m.sum‖₊ ≤ B := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a m ih =>
    rw [Multiset.sum_cons]
    refine (IsUltrametricDist.nnnorm_add_le_max _ _).trans (max_le (h a (Multiset.mem_cons_self _ _))
      (ih fun x hx => h x (Multiset.mem_cons_of_mem hx)))
end GroundTheory.PAdicHodge
