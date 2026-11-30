-- Prove2me | solution 1 for PositivityTheory.HtPt.Kftwo.exists_biq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T02:28:52.11482+00:00
-- url     : https://prove2.me/submissions/d18e19c9-3821-4e0e-a46b-addefc640f1f

import Mathlib
import Definitions.hex_26.hex_e0.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_KftwoHostA
import Theorems.hex_5a.hex_25.Thm_PositivityTheory_HtPt_Kftwo_fact1
import Theorems.hex_61.hex_64.Thm_PositivityTheory_HtPt_Kftwo_fact2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Kftwo
variable (m : ℕ)
attribute [local simp] QuadraticAlgebra.re_one QuadraticAlgebra.im_one
namespace PositivityTheory.HtPt.Kftwo
theorem _root_.solution (hp : (4 * m - 1).Prime) :
    ∃ (F : Type) (_ : Field F) (_ : CharZero F), Nonempty (Biq F m) := by
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with rfl | h
    · simp [Nat.not_prime_zero] at hp
    · exact h
  have := Fact.mk (fact1 m hm)
  have := Fact.mk (fact2 m hp)
  have hc : ∀ a : ℚ, (a : (Q2 m)) = ⟨⟨a, 0⟩, 0⟩ := fun a => by
    have := map_ratCast ((algebraMap (Q1 m) (Q2 m)).comp (algebraMap ℚ (Q1 m))) a
    rw [← this]; rfl
  let τ : (Q2 m) →+* (Q2 m) :=
    { toFun := fun z => ⟨star z.re, star z.im⟩
      map_one' := by ext1 <;> simp
      map_zero' := by ext1 <;> simp
      map_add' := fun x y => by ext1 <;> simp
      map_mul' := fun x y => by ext1 <;> simp }
  refine ⟨(Q2 m), inferInstance, inferInstance, ⟨⟨⟨⟨0, 1⟩, 0⟩, ⟨0, 1⟩, ?_, ?_, fun x => ?_, fun a b c e h => ?_,
    starRingEnd (Q2 m), τ, ?_, ?_, ?_, ?_⟩⟩⟩
  · ext <;> simp
  · ext <;> simp
  · refine ⟨x.re.re, x.re.im, x.im.re, x.im.im, ?_⟩
    simp only [hc]
    ext <;> simp
  · simp only [hc] at h
    have h1 := congrArg (fun z : (Q2 m) => z.re.re) h
    have h2 := congrArg (fun z : (Q2 m) => z.re.im) h
    have h3 := congrArg (fun z : (Q2 m) => z.im.re) h
    have h4 := congrArg (fun z : (Q2 m) => z.im.im) h
    simp at h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  · rw [starRingEnd_apply]; ext <;> simp
  · rw [starRingEnd_apply]; ext <;> simp
  · ext <;> simp [τ]
  · ext <;> simp [τ]
end PositivityTheory.HtPt.Kftwo
