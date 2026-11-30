-- Prove2me | solution 1 for GroundTheory.Automorphic.GodementJacquet.exists_eval_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T09:20:00.956353+00:00
-- url     : https://prove2.me/submissions/551c5499-9e8a-4e0b-9c19-737ba23be00c

import Mathlib
import Definitions.hex_db.hex_ae.Def_GroundTheory_AutomorphicForms_GL2_GJLaurentIdeal
import Definitions.hex_34.hex_fb.Def_GroundTheory_AutomorphicForms_GL2_GJZetaCore
import Definitions.hex_12.hex_1f.Def_GroundTheory_AutomorphicForms_GL2_GJLocalZeta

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
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.GodementJacquet
open Matrix GLnLocal Parabolic MeasureTheory Polynomial
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ} [MeasurableSpace (GL (Fin n) F)] [BorelSpace (GL (Fin n) F)]
  {V : Type*} [AddCommGroup V] [Module ℂ V]
namespace GroundTheory.Automorphic.GodementJacquet
theorem _root_.solution {Q : ℂ[X]} (hQ : Q ≠ 0) :
    ∃ ε > 0, ∀ x : ℂ, x ≠ 0 → ‖x‖ < ε → Q.eval x ≠ 0 := by
  classical
  set S : Finset ℝ := ((Q.roots.toFinset).filter (· ≠ 0)).image (‖·‖)
  by_cases hS : S.Nonempty
  · refine ⟨S.min' hS, ?_, fun x hx hxε hQx => ?_⟩
    · obtain ⟨y, hy, hyeq⟩ := Finset.mem_image.1 (S.min'_mem hS)
      rw [← hyeq]
      exact norm_pos_iff.2 (Finset.mem_filter.1 hy).2
    · have hmem : ‖x‖ ∈ S := Finset.mem_image.2 ⟨x, Finset.mem_filter.2
        ⟨Multiset.mem_toFinset.2 ((mem_roots hQ).2 hQx), hx⟩, rfl⟩
      exact absurd (S.min'_le _ hmem) (not_le.2 hxε)
  · refine ⟨1, one_pos, fun x hx _ hQx => hS ⟨‖x‖, Finset.mem_image.2 ⟨x, Finset.mem_filter.2
      ⟨Multiset.mem_toFinset.2 ((mem_roots hQ).2 hQx), hx⟩, rfl⟩⟩⟩
end GroundTheory.Automorphic.GodementJacquet
