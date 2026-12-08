-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.affine_minorant_and_cash_contact
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T13:56:51.41098+00:00
-- url     : https://prove2.me/submissions/95ae16d0-cbd2-4f27-9bbc-e720c818a39a

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Tactic.Linarith

open Set
set_option autoImplicit false

theorem solution (v : ℝ → ℝ) (S K : ℝ) (hK : 0 ≤ K) (hK1 : K ≤ 1)
    (hn : ∀ x < 0, v x = S+K*x) (h0 : S ≤ v 0)
    (hc : ContinuousOn v (Ici 0)) (hr : ContDiffOn ℝ 1 v (Ioi 0))
    (hg : ∀ x > 0, 1 ≤ deriv v x) :
    (∀ x ≥ 0, x+S ≤ v x) ∧ (∀ x, S+K*x ≤ v x) ∧
      (∀ a b : ℝ, 0 ≤ a → a ≤ b → b-a ≤ v b-v a) ∧ Monotone v := by
  let f := fun x => v x-x
  have hf : ContinuousOn f (Ici 0) := hc.sub continuous_id.continuousOn
  have hd (x : ℝ) (hx : x ∈ interior (Ici (0 : ℝ))) :
      DifferentiableAt ℝ v x := by
    rw [interior_Ici] at hx
    exact (hr.differentiableOn (by norm_num) x hx).differentiableAt (isOpen_Ioi.mem_nhds hx)
  have hmon : MonotoneOn f (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici _) hf
      (fun x hx => ((hd x hx).sub differentiableAt_id).differentiableWithinAt) ?_
    intro x hx
    have hh := hd x hx
    rw [interior_Ici] at hx
    change 0 ≤ deriv (fun z => v z-z) x
    rw [show deriv (fun z => v z-z) x = deriv v x-1 from (hh.hasDerivAt.sub (hasDerivAt_id x)).deriv]
    exact sub_nonneg.mpr (hg x hx)
  have hs (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) : b-a ≤ v b-v a := by
    have h := hmon (show a∈Ici 0 from ha) (show b∈Ici 0 from ha.trans hab) hab
    dsimp [f] at h
    linarith
  have he (x : ℝ) (hx : 0 ≤ x) : x+S ≤ v x := by
    linarith [hs 0 x le_rfl hx]
  have ha (x : ℝ) : S+K*x ≤ v x := by
    by_cases hx : 0 ≤ x
    · have h := mul_nonneg (sub_nonneg.mpr hK1) hx
      linarith [he x hx]
    · rw [hn x (not_le.mp hx)]
  refine ⟨he,ha,hs,?_⟩
  intro a b hab
  by_cases hb : b < 0
  · rw [hn a (hab.trans_lt hb),hn b hb]
    exact add_le_add_right (mul_le_mul_of_nonneg_left hab hK) S
  · by_cases ha' : 0 ≤ a
    · linarith [hs a b ha' hab]
    · rw [hn a (not_le.mp ha')]
      exact (add_le_add_right (mul_le_mul_of_nonneg_left hab hK) S).trans (ha b)
