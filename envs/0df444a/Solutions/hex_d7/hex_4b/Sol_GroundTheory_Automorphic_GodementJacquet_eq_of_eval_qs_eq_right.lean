-- Prove2me | solution 1 for GroundTheory.Automorphic.GodementJacquet.eq_of_eval_qs_eq_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T10:27:58.627144+00:00
-- url     : https://prove2.me/submissions/355d7e68-d2f8-433a-98f6-2e921a23c7cd

import Mathlib
import Definitions.hex_12.hex_1f.Def_GroundTheory_AutomorphicForms_GL2_GJLocalZeta
import Definitions.hex_38.hex_f0.Def_GroundTheory_AutomorphicForms_GL2_GJFERat
import Theorems.hex_a7.hex_4d.Thm_GroundTheory_Automorphic_GodementJacquet_eq_of_eval_eq
import Theorems.hex_93.hex_d0.Thm_GroundTheory_Automorphic_GodementJacquet_exists_qs_of_small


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
theorem _root_.solution {R₁ R₂ : RatFunc ℂ} {s₁ : ℝ}
    (h : ∀ s : ℂ, s₁ < s.re →
      R₁.eval (RingHom.id ℂ) (qs F s) = R₂.eval (RingHom.id ℂ) (qs F s)) : R₁ = R₂ := by
  obtain ⟨ε, hε, hs⟩ := exists_qs_of_small (F := F) s₁
  exact eq_of_eval_eq hε fun x hx hxε => by
    obtain ⟨s, hs1, rfl⟩ := hs x hx hxε
    exact h s hs1
end GroundTheory.Automorphic.GodementJacquet
