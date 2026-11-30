-- Prove2me | solution 1 for GroundTheory.Automorphic.GodementJacquet.exists_norm_gt_eval_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T10:28:11.525831+00:00
-- url     : https://prove2.me/submissions/e83a4446-7e84-4315-a0bc-a8d8ffb66cbe

import Mathlib
import Definitions.hex_12.hex_1f.Def_GroundTheory_AutomorphicForms_GL2_GJLocalZeta
import Definitions.hex_38.hex_f0.Def_GroundTheory_AutomorphicForms_GL2_GJFERat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.GodementJacquet
open Polynomial
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
namespace GroundTheory.Automorphic.GodementJacquet
theorem _root_.solution {Q : ℂ[X]} (hQ : Q ≠ 0) :
    ∃ B : ℝ, 0 < B ∧ ∀ x : ℂ, B < ‖x‖ → Q.eval x ≠ 0 := by
  classical
  refine ⟨1 + ∑ r ∈ Q.roots.toFinset, ‖r‖, by positivity, fun x hx hQx => ?_⟩
  have hr : x ∈ Q.roots.toFinset := Multiset.mem_toFinset.2 ((mem_roots hQ).2 hQx)
  have := Finset.single_le_sum (f := fun r : ℂ => ‖r‖) (fun r _ => norm_nonneg r) hr
  linarith
end GroundTheory.Automorphic.GodementJacquet
