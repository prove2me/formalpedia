-- Prove2me | solution 1 for GlobalTheory.LieFaithful.mem_sq_of_tanHom_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T21:02:08.938015+00:00
-- url     : https://prove2.me/submissions/1fc021c9-5da3-44af-a2d2-dee999e2b598

import Mathlib
import Definitions.hex_c7.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapEqZeroOfCommuteDoubling
import Theorems.hex_44.hex_c7.Thm_GlobalTheory_LieFaithful_tanHom_fst
import Theorems.hex_72.hex_17.Thm_GlobalTheory_LieFaithful_tanHom_snd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LieFaithful
open IsLocalRing
variable {k R : Type} [Field k] [CommRing R] [Algebra k R] (ev : R →ₐ[k] k)
namespace GlobalTheory.LieFaithful
theorem _root_.solution (x : R) (h : ∀ lam, tanHom ev lam x = 0) : x ∈ RingHom.ker ev ^ 2 := by
  have h0 : ev x = 0 := by rw [← tanHom_fst ev 0, h]; rfl
  have h1 : cotPart ev x = 0 := by
    refine (Module.forall_dual_apply_eq_zero_iff k _).1 fun lam => ?_
    rw [← tanHom_snd ev lam, h]; rfl
  rw [cotPart, Ideal.toCotangent_eq_zero] at h1
  simpa [kerPart, h0] using h1
end GlobalTheory.LieFaithful
