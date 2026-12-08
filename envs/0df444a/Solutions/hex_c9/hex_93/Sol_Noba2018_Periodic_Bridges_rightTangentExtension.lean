-- Prove2me | solution 1 for Noba2018.Periodic.Bridges.rightTangentExtension
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T18:40:58.171865+00:00
-- url     : https://prove2.me/submissions/3bdbe829-c337-492c-80de-5d2fa44c5976

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Topology.Order.OrderClosed
open Set Filter
open scoped Topology
noncomputable section
set_option autoImplicit false

theorem solution (f f' : ℝ → ℝ) (b : ℝ)
    (hd : ∀ x ≥ b, HasDerivAt f (f' x) x)
    (hc : ContinuousOn f' (Ici b)) :
    ∃ F F' : ℝ → ℝ, (∀ x ≥ b, F x = f x ∧ F' x = f' x) ∧
      (∀ x, HasDerivAt F (F' x) x) ∧ Continuous F' := by
  let l := fun x : ℝ => f b + (x-b)*f' b
  let F := fun x : ℝ => if b ≤ x then f x else l x
  let F' := fun x : ℝ => f' (max b x)
  have hl (x : ℝ) : HasDerivAt l (f' b) x := by
    dsimp [l]
    simpa using (((hasDerivAt_id x).sub_const b).mul_const (f' b)).const_add (f b)
  have hleft (x : ℝ) (hx : x ≤ b) : F x = l x := by
    rcases hx.lt_or_eq with hx | rfl
    · exact if_neg (not_le_of_gt hx)
    · simp [F, l]
  have hright (x : ℝ) (hx : b ≤ x) : F x = f x := if_pos hx
  refine ⟨F,F',fun x hx => ⟨hright x hx,by simp [F',max_eq_right hx]⟩,?_,?_⟩
  · intro x
    rcases lt_trichotomy x b with hxb | heq | hbx
    · rw [show F' x = f' b by simp [F',max_eq_left hxb.le]]
      apply (hl x).congr_of_eventuallyEq
      filter_upwards [Iio_mem_nhds hxb] with t ht
      exact hleft t ht.le
    · subst x
      rw [show F' b = f' b by simp [F']]
      have hR : HasDerivWithinAt F (f' b) (Ici b) b :=
        (hd b le_rfl).hasDerivWithinAt.congr (fun t ht => hright t ht) (hright b le_rfl)
      have hL : HasDerivWithinAt F (f' b) (Iic b) b :=
        (hl b).hasDerivWithinAt.congr (fun t ht => hleft t ht) (hleft b le_rfl)
      rw [← hasDerivWithinAt_univ, ← Iic_union_Ici]
      exact hL.union hR
    · rw [show F' x = f' x by simp [F',max_eq_right hbx.le]]
      apply (hd x hbx.le).congr_of_eventuallyEq
      filter_upwards [Ioi_mem_nhds hbx] with t ht
      exact hright t ht.le
  · exact hc.comp_continuous (continuous_const.max continuous_id)
      (fun x => mem_Ici.mpr (le_max_left b x))
