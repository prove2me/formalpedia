-- Prove2me | solution 1 for GroundTheory.Automorphic.GJGlobal.Unfold.tsum_eq_tsum_quotient
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T13:37:48.876358+00:00
-- url     : https://prove2.me/submissions/592aacdf-528a-430c-9468-d636bf025749

import Mathlib
import Definitions.hex_fa.hex_53.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalUnfoldCount

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Function
open scoped ENNReal
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.GJGlobal
noncomputable section
open GroundTheory.Automorphic.GJGlobal.Unfold
namespace GroundTheory.Automorphic.GJGlobal.Unfold
theorem _root_.solution {α : Type*} [Group α] (s : Subgroup α) (f : α → ℝ≥0∞) :
    ∑' a, f a = ∑' c : α ⧸ s, ∑' b : s, f (c.out * b) := by
  have hbij : Bijective (fun x : (α ⧸ s) × s => x.1.out * (x.2 : α)) := by
    constructor
    · rintro ⟨c, b⟩ ⟨c', b'⟩ hx
      simp only at hx
      have hc : c = c' := by
        have h1 : (QuotientGroup.mk (c.out * (b : α)) : α ⧸ s) = c := by
          rw [QuotientGroup.mk_mul_of_mem _ b.2, QuotientGroup.out_eq']
        have h2 : (QuotientGroup.mk (c'.out * (b' : α)) : α ⧸ s) = c' := by
          rw [QuotientGroup.mk_mul_of_mem _ b'.2, QuotientGroup.out_eq']
        rw [← h1, ← h2, hx]
      subst hc
      exact Prod.ext rfl (Subtype.ext (mul_left_cancel hx))
    · intro a
      refine ⟨(QuotientGroup.mk a, ⟨(QuotientGroup.mk a : α ⧸ s).out⁻¹ * a, ?_⟩), ?_⟩
      · rw [← QuotientGroup.eq, QuotientGroup.out_eq']
      · simp
  rw [← (Equiv.ofBijective _ hbij).tsum_eq]
  exact ENNReal.tsum_prod (f := fun (c : α ⧸ s) (b : s) => f (c.out * b))
end GroundTheory.Automorphic.GJGlobal.Unfold
