-- Prove2me | solution 1 for FollowCustomers.SmallCost.eq_x_xi
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T02:32:03.991947+00:00
-- url     : https://prove2.me/submissions/4c972321-81fb-4dd3-9ee9-cda52c6d5c97

import Mathlib
import Definitions.hex_3e.hex_cc.Def_FollowCustomers_SmallCost_Model
open Filter Topology

open FollowCustomers.SmallCost in
theorem solution (P : Params) (K xl xs : ℝ) (hP : P.Standing) :
    (Eq14 P K xl xs → EqX P K xl xs) ∧ (Eq15 P K xl xs → EqXI P K xl xs) := by
  have hd : ∀ x, deriv (pid P) x = -(2 * P.δ / 3) * (1 + P.δ * (1 - 2 * x) / 3) := by
    intro x
    have h : HasDerivAt (pid P) ((1/2) * (2 * (1 + P.δ * (1 - 2 * x) / 3) ^ 1 * (P.δ * (-2) / 3))) x := by
      unfold pid
      have h1 : HasDerivAt (fun x : ℝ => 1 + P.δ * (1 - 2 * x) / 3) (P.δ * (-2) / 3) x := by
        have := (((hasDerivAt_id x).const_mul 2).const_sub 1).const_mul P.δ |>.div_const 3 |>.const_add 1
        exact this.congr_deriv (by ring)
      exact (h1.pow 2).const_mul (1/2) |>.congr_deriv (by simp)
    rw [h.deriv]; ring
  have hl : 0 < lam P := by
    unfold lam
    apply Real.sqrt_pos.mpr
    obtain ⟨h1, h2, _⟩ := hP
    positivity
  have hG : 0 < Gf P xl xs := Real.exp_pos _
  have hps : pid P xs = pstar P xs ^ 2 / 2 := by unfold pid pstar; ring
  have hpl : pid P (1 - xl) = plow P xl ^ 2 / 2 := by unfold pid plow; ring
  have hds : deriv (pid P) xs = -(2 * P.δ / 3) * pstar P xs := by rw [hd]; unfold pstar; ring
  have hdl : deriv (pid P) (1 - xl) = -(2 * P.δ / 3) * plow P xl := by rw [hd]; unfold plow; ring
  have e1 : lam P ≠ 0 := hl.ne'
  constructor
  · intro h
    unfold Eq14 at h
    have hden : den14 P K xl ≠ 0 := by
      intro h0; rw [h0, div_zero] at h; exact hG.ne' h
    rw [eq_div_iff hden] at h
    unfold num14 den14 at h
    rw [hps, hpl, hds, hdl] at h
    unfold pis at h
    unfold EqX
    linear_combination 2 * h
  · intro h
    unfold Eq15 at h
    have hden : den15 P K xs ≠ 0 := by
      intro h0; rw [h0, div_zero] at h; exact hG.ne' h
    rw [eq_div_iff hden] at h
    unfold num15 den15 at h
    rw [hps, hpl, hds, hdl] at h
    unfold pis at h
    unfold EqXI
    linear_combination 2 * h
